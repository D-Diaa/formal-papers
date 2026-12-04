module

public import PaperLib.LinearAlgebra.BilinearForm.CartanInvolution
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Hermitian Spectral Alignment of Real Slices and Mixed Tensor Action

Given a complex symmetric bilinear space `(E, gℂ)` (`[FiniteDimensional ℂ E]`) together with a
real slice `V` (intrinsic conjugation `σ`) and a compact real slice `W` (intrinsic conjugation
`τ`, positive-definite Hermitian space `CompactSliceSpace hgℂ hW`), the composition `N = σ ∘ τ` is
a `ℂ`-linear self-adjoint operator with nonzero real eigenvalues on `CompactSliceSpace hgℂ hW`.
Its spectral power `P^t = |N|^t` (`alignmentPower`) and sign involution `J = sign(N)`
(`alignmentSign`) satisfy:

1. `alignmentCartanInvolution`: `J` restricts to a linear Cartan involution of
   `(V, gℂ.realSliceForm V)`.
2. `alignmentPower (-1 / 2)` is a `ℂ`-linear `gℂ`-isometry carrying `V` to a real slice compatible
   with `W` (and `alignmentPower (1 / 2)` carries `W` to a compact real slice compatible with `V`).
3. Any `(k, m)` mixed tensor in `(⨂^k E) ⊗ (⨂^m E^*)` fixed by both `mixedTensorConj σ` and
   `mixedTensorConj τ` is invariant under `mixedTensorAut (alignmentPower t)` for all `t : ℝ`
   (yielding invariance of vectors, endomorphisms, bilinear forms, `(1, 2)`-, and `(1, 3)`-maps).
4. **Abelian triple alignment**: any pair of compatible real slices `(V₁, V₂)` can be mapped by a
   simultaneous `ℂ`-linear `gℂ`-isometry into a compatible real-slice triple `(φ(V₁), φ(V₂), W)`.
5. Concrete nondegenerate witnesses on `ℝ × ℝ` (`minkowskiTwoForm` / `shearedInvolution`) and
   `Fin 3 → ℂ` (`lorentzThreeRealSlice`, `euclideanThreeRealSlice`).

## Main declarations

* `PiTensorProduct.conjMap`, `Module.Dual.conjMap`, `TensorProduct.mixedAut`,
  `TensorProduct.mixedConj`
* `LinearMap.BilinForm.alignmentPower`, `LinearMap.BilinForm.alignmentSign`,
  `LinearMap.BilinForm.alignmentCartanInvolution`,
  `LinearMap.BilinForm.isCartanInvolution_alignmentCartanInvolution`,
  `LinearMap.BilinForm.alignmentPower_neg_half_isRealSlice_and_compatible`,
  `LinearMap.BilinForm.alignmentPower_half_isCompactRealSlice_and_compatible`,
  `LinearMap.BilinForm.alignmentPower_mixedTensorAut`,
  `LinearMap.BilinForm.alignmentSign_mixedTensorAut`,
  `LinearMap.BilinForm.alignmentPower_apply_eq_self`,
  `LinearMap.BilinForm.alignmentPower_conj_endomorphism`,
  `LinearMap.BilinForm.exists_isCompatibleRealSliceTriple_map`
* `LinearMap.BilinForm.minkowskiTwoForm`, `LinearMap.BilinForm.shearedInvolution`,
  `LinearMap.BilinForm.not_isCartanInvolution_shearedInvolution`,
  `LinearMap.BilinForm.lorentzThreeComplexForm`, `LinearMap.BilinForm.lorentzThreeRealSlice`,
  `LinearMap.BilinForm.euclideanThreeRealSlice`
-/

public section

open scoped ComplexConjugate TensorProduct

section MixedTensors

namespace PiTensorProduct

private noncomputable def conjAddHom {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k : ℕ) :
    (⨂[ℂ] _ : Fin k, E) →+ (⨂[ℂ] _ : Fin k, E) :=
  PiTensorProduct.liftAddHom
    (fun p : ℂ × (Fin k → E) ↦ starRingEnd ℂ p.1 • PiTensorProduct.tprod ℂ (fun i ↦ σ (p.2 i)))
    (fun r f i hf ↦ by
      dsimp only
      have hz : (fun j ↦ σ (f j)) i = 0 := by simp [hf]
      rw [(PiTensorProduct.tprod ℂ).map_coord_zero i hz, smul_zero])
    (fun _ ↦ by simp)
    (fun r f i m₁ m₂ ↦ by
      classical
      dsimp only
      have hupd (z : E) : (fun t ↦ σ (Function.update f i z t)) =
          Function.update (fun t ↦ σ (f t)) i (σ z) :=
        funext fun t ↦ by by_cases h : t = i <;> simp [h]
      rw [hupd, hupd, hupd, ← smul_add, ← (PiTensorProduct.tprod ℂ).map_update_add, map_add])
    (fun r₁ r₂ f ↦ by dsimp only; rw [map_add, add_smul])
    (fun r f i r' ↦ by
      classical
      dsimp only
      have hupd (z : E) : (fun t ↦ σ (Function.update f i z t)) =
          Function.update (fun t ↦ σ (f t)) i (σ z) :=
        funext fun t ↦ by by_cases h : t = i <;> simp [h]
      have hself : Function.update (fun t ↦ σ (f t)) i (σ (f i)) = (fun t ↦ σ (f t)) :=
        Function.update_eq_self i _
      rw [hupd, map_smulₛₗ, (PiTensorProduct.tprod ℂ).map_update_smul, RingHom.id_apply, hself,
        smul_smul, map_mul, mul_comm])

private lemma conjAddHom_tprodCoeff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k : ℕ) (r : ℂ) (f : Fin k → E) :
    conjAddHom σ k (PiTensorProduct.tprodCoeff ℂ r f) =
      starRingEnd ℂ r • PiTensorProduct.tprod ℂ (fun i ↦ σ (f i)) := rfl

/-- Semilinear `⨂^k` map induced by a conjugate-linear map `σ : E →ₛₗ[starRingEnd ℂ] E`. -/
noncomputable def conjMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k : ℕ) :
    (⨂[ℂ] _ : Fin k, E) →ₛₗ[starRingEnd ℂ] (⨂[ℂ] _ : Fin k, E) where
  toFun := conjAddHom σ k
  map_add' := (conjAddHom σ k).map_add
  map_smul' c x := by
    refine PiTensorProduct.induction_on' x ?_ ?_
    · intro r f
      rw [PiTensorProduct.smul_tprodCoeff', smul_eq_mul, conjAddHom_tprodCoeff,
        conjAddHom_tprodCoeff, map_mul, mul_smul]
    · intro x y hx hy
      rw [smul_add, (conjAddHom σ k).map_add, hx, hy,
        (conjAddHom σ k).map_add, smul_add]

@[simp, grind =]
theorem conjMap_tprod {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k : ℕ) (f : Fin k → E) :
    conjMap σ k (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (fun i ↦ σ (f i)) := by
  change conjAddHom σ k (PiTensorProduct.tprod ℂ f) = _
  have ht : PiTensorProduct.tprod ℂ f = PiTensorProduct.tprodCoeff ℂ 1 f :=
    congrFun PiTensorProduct.tprod_eq_tprodCoeff_one f
  rw [ht, conjAddHom_tprodCoeff, map_one, one_smul]

@[simp]
theorem conjMap_conjMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (hσ : Function.Involutive σ) (k : ℕ)
    (x : ⨂[ℂ] _ : Fin k, E) :
    conjMap σ k (conjMap σ k x) = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f => simp [map_smulₛₗ, conjMap_tprod, hσ _]
  | add x y hx hy => simp [map_add, hx, hy]

end PiTensorProduct

namespace Module.Dual

/-- Dual conjugate-linear map `α ↦ (v ↦ conj (α (σ v)))` induced by `σ : E →ₛₗ[starRingEnd ℂ] E`. -/
def conjMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) :
    Module.Dual ℂ E →ₛₗ[starRingEnd ℂ] Module.Dual ℂ E where
  toFun α :=
    { toFun := fun v ↦ starRingEnd ℂ (α (σ v))
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
  map_add' α β := by ext v; simp
  map_smul' c α := by ext v; simp

/-- Definitional evaluation formula for `Module.Dual.conjMap`. -/
theorem conjMap_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (α : Module.Dual ℂ E) (v : E) :
    conjMap σ α v = starRingEnd ℂ (α (σ v)) := by rfl

@[simp, grind =]
theorem conjMap_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (α : Module.Dual ℂ E) (v : E) :
    conjMap σ α v = starRingEnd ℂ (α (σ v)) := by rfl

/-- `Module.Dual.conjMap σ` is involutive whenever `σ` is involutive. -/
theorem conjMap_involutive {E : Type*} [AddCommGroup E] [Module ℂ E]
    {σ : E →ₛₗ[starRingEnd ℂ] E} (hσ : Function.Involutive σ) :
    Function.Involutive (conjMap σ) := fun α ↦ by
  ext v; simp [hσ v]

end Module.Dual

namespace TensorProduct

/-- Functorial `(k, m)` mixed-tensor automorphism `(⨂^k E) ⊗ (⨂^m E^*) ≃ₗ[ℂ] (⨂^k E) ⊗ (⨂^m E^*)`
induced by `φ : E ≃ₗ[ℂ] E`: `φ` acts covariantly on `⨂^k E` and `(φ⁻¹)ᵀ` acts contravariantly
on `⨂^m E^*`. -/
noncomputable def mixedAut {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ : E ≃ₗ[ℂ] E) (k m : ℕ) :
    ((⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) ≃ₗ[ℂ]
      ((⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) :=
  TensorProduct.congr
    (PiTensorProduct.congr fun _ : Fin k ↦ φ)
    (PiTensorProduct.congr fun _ : Fin m ↦ φ.dualMap.symm)

/-- Definitional expansion of `TensorProduct.mixedAut`. -/
theorem mixedAut_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ : E ≃ₗ[ℂ] E) (k m : ℕ) :
    mixedAut φ k m =
      TensorProduct.congr
        (PiTensorProduct.congr fun _ : Fin k ↦ φ)
        (PiTensorProduct.congr fun _ : Fin m ↦ φ.dualMap.symm) := by rfl

@[simp, grind =]
theorem mixedAut_tmul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ : E ≃ₗ[ℂ] E) (k m : ℕ) (x : Fin k → E) (α : Fin m → Module.Dual ℂ E) :
    mixedAut φ k m ((PiTensorProduct.tprod ℂ x) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ α)) =
      (PiTensorProduct.tprod ℂ fun i ↦ φ (x i)) ⊗ₜ[ℂ]
        (PiTensorProduct.tprod ℂ fun j ↦ φ.dualMap.symm (α j)) := by
  simp [mixedAut]

/-- Conjugate-linear endomorphism on `(⨂^k E) ⊗ (⨂^m E^*)` induced by
`σ : E →ₛₗ[starRingEnd ℂ] E`. -/
noncomputable def mixedConj {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k m : ℕ) :
    ((⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) →ₛₗ[starRingEnd ℂ]
      ((⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) :=
  TensorProduct.map (PiTensorProduct.conjMap σ k)
    (PiTensorProduct.conjMap (Module.Dual.conjMap σ) m)

/-- Definitional expansion of `TensorProduct.mixedConj`. -/
theorem mixedConj_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k m : ℕ) :
    mixedConj σ k m =
      TensorProduct.map (PiTensorProduct.conjMap σ k)
        (PiTensorProduct.conjMap (Module.Dual.conjMap σ) m) := by
  rfl

@[simp, grind =]
theorem mixedConj_tmul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (k m : ℕ) (x : Fin k → E) (α : Fin m → Module.Dual ℂ E) :
    mixedConj σ k m ((PiTensorProduct.tprod ℂ x) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ α)) =
      (PiTensorProduct.tprod ℂ fun i ↦ σ (x i)) ⊗ₜ[ℂ]
        (PiTensorProduct.tprod ℂ fun j ↦ Module.Dual.conjMap σ (α j)) := by
  simp [mixedConj]

@[simp]
theorem mixedConj_mixedConj {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (hσ : Function.Involutive σ) (k m : ℕ)
    (T : (⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) :
    mixedConj σ k m (mixedConj σ k m T) = T := by
  refine TensorProduct.inductionOn T ?_ ?_
  · intro u v
    change TensorProduct.map (PiTensorProduct.conjMap σ k)
        (PiTensorProduct.conjMap (Module.Dual.conjMap σ) m)
      (TensorProduct.map (PiTensorProduct.conjMap σ k)
        (PiTensorProduct.conjMap (Module.Dual.conjMap σ) m)
        (u ⊗ₜ[ℂ] v)) =
      u ⊗ₜ[ℂ] v
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, PiTensorProduct.conjMap_conjMap σ hσ k u,
      PiTensorProduct.conjMap_conjMap (Module.Dual.conjMap σ)
        (Module.Dual.conjMap_involutive hσ) m v]
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]

end TensorProduct

end MixedTensors

namespace LinearMap.BilinForm

section SpectralAlignment

open PaperLib.IsMaximalTotallyReal (conjugation conjugation_conjugation conjugation_eq_self_iff
  conjugation_apply_of_mem conjugation_map_linearEquiv conjEnd conjEnd_apply
  mapsTo_iff_conjEnd_eq_self)

private noncomputable def diagLinearEquiv {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0) :
    M ≃ₗ[𝕜] M :=
  b.equivFun.trans ((LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfNeZero 𝕜 𝕜 (d i) (hd i)).trans b.equivFun.symm)

private lemma diagLinearEquiv_repr_apply {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0)
    (v : M) (i : ι) :
    b.repr (diagLinearEquiv b d hd v) i = d i * b.repr v i := by
  change b.equivFun (b.equivFun.symm fun j ↦ d j • b.equivFun v j) i = d i * b.repr v i
  rw [b.equivFun.apply_symm_apply]
  exact smul_eq_mul (d i) (b.repr v i)

private lemma diagLinearEquiv_apply_basis {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0) (i : ι) :
    diagLinearEquiv b d hd (b i) = d i • b i := by
  classical
  refine b.ext_elem fun k ↦ ?_
  rw [diagLinearEquiv_repr_apply, map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

private lemma diagLinearEquiv_one {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype ι] (b : Module.Basis ι 𝕜 M) (hd : ∀ _ : ι, (1 : 𝕜) ≠ 0) :
    diagLinearEquiv b (fun _ ↦ 1) hd = LinearEquiv.refl 𝕜 M := by
  ext v; refine b.ext_elem fun i ↦ ?_
  rw [diagLinearEquiv_repr_apply, one_mul, LinearEquiv.refl_apply]

private lemma diagLinearEquiv_mul {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype ι] (b : Module.Basis ι 𝕜 M) {d₁ d₂ : ι → 𝕜} (hd₁ : ∀ i, d₁ i ≠ 0)
    (hd₂ : ∀ i, d₂ i ≠ 0) (hd₁₂ : ∀ i, d₁ i * d₂ i ≠ 0) :
    diagLinearEquiv b (fun i ↦ d₁ i * d₂ i) hd₁₂ =
      (diagLinearEquiv b d₁ hd₁).trans (diagLinearEquiv b d₂ hd₂) := by
  ext v; refine b.ext_elem fun i ↦ ?_
  rw [LinearEquiv.trans_apply, diagLinearEquiv_repr_apply, diagLinearEquiv_repr_apply,
    diagLinearEquiv_repr_apply, mul_comm (d₁ i) (d₂ i), mul_assoc]

private lemma diagLinearEquiv_symm {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype ι] (b : Module.Basis ι 𝕜 M) {d : ι → 𝕜} (hd : ∀ i, d i ≠ 0)
    (hinv : ∀ i, (d i)⁻¹ ≠ 0) :
    (diagLinearEquiv b d hd).symm = diagLinearEquiv b (fun i ↦ (d i)⁻¹) hinv := by
  ext v; apply (diagLinearEquiv b d hd).injective; refine b.ext_elem fun i ↦ ?_
  rw [LinearEquiv.apply_symm_apply, diagLinearEquiv_repr_apply, diagLinearEquiv_repr_apply,
    ← mul_assoc, mul_inv_cancel₀ (hd i), one_mul]

private lemma diagLinearEquiv_apply_of_eigen {𝕜 M ι τ : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) {N : M →ₗ[𝕜] M} {μ : ι → τ} (c : τ → 𝕜)
    (hN : ∀ i, N (b i) = c (μ i) • b i) (cinj : Function.Injective c)
    {d : ι → 𝕜} (hd : ∀ i, d i ≠ 0) (f : τ → 𝕜) (hdf : ∀ i, d i = f (μ i))
    {w : M} {α : τ} (hw : N w = c α • w) :
    diagLinearEquiv b d hd w = f α • w := by
  classical
  have hNw : ∀ k, b.repr (N w) k = c (μ k) * b.repr w k := fun k ↦ by
    rw [← b.sum_repr w, map_sum]
    simp only [map_smul, hN]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [b.repr_self, mul_comm]
    · intro i _ hik; simp [b.repr_self, hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  refine b.ext_elem fun k ↦ ?_
  rw [diagLinearEquiv_repr_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hwk : b.repr w k = 0
  · simp [hwk]
  · have hμk : c (μ k) * b.repr w k = c α * b.repr w k := by
      rw [← hNw k, hw, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hdf k, cinj (mul_right_cancel₀ hwk hμk)]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The `ℂ`-linear operator `N = σ ∘ τ` on `CompactSliceSpace hgℂ hW`. -/
noncomputable def alignmentOperator {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    CompactSliceSpace hgℂ hW →ₗ[ℂ] CompactSliceSpace hgℂ hW where
  toFun x :=
    ⟨conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal x.val)⟩
  map_add' x y := by ext; simp
  map_smul' c x := by
    ext
    change conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal (c • x.val)) = _
    simp [map_smulₛₗ]

omit [FiniteDimensional ℂ E] in
private lemma alignmentOperator_val {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (x : CompactSliceSpace hgℂ hW) :
    (alignmentOperator hgℂ hV hW x).val =
      conjugation hV.isMaximalTotallyReal
        (conjugation hW.isRealSlice.isMaximalTotallyReal x.val) :=
  rfl

omit [FiniteDimensional ℂ E] in
private lemma isSymmetric_alignmentOperator {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    (alignmentOperator hgℂ hV hW).IsSymmetric := fun x y ↦ by
  rw [CompactSliceSpace.inner_apply, CompactSliceSpace.inner_apply, alignmentOperator_val,
    alignmentOperator_val]
  let σ := conjugation hV.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  have h1 : gℂ (τ (σ (τ x.val))) y.val = starRingEnd ℂ (gℂ (σ (τ x.val)) (τ y.val)) := by
    have hs := hW.isRealSlice.apply_conjugation (σ (τ x.val)) (τ y.val)
    change gℂ (τ (σ (τ x.val))) (τ (τ y.val)) = star (gℂ (σ (τ x.val)) (τ y.val)) at hs
    rw [conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal, Complex.star_def] at hs
    exact hs
  have h2 : gℂ (σ (τ x.val)) (τ y.val) =
      starRingEnd ℂ (gℂ (τ x.val) (σ (τ y.val))) := by
    have hs := hV.apply_conjugation (τ x.val) (σ (τ y.val))
    change gℂ (σ (τ x.val)) (σ (σ (τ y.val))) = star (gℂ (τ x.val) (σ (τ y.val))) at hs
    rw [conjugation_conjugation hV.isMaximalTotallyReal, Complex.star_def] at hs
    exact hs
  rw [h1, h2, Complex.conj_conj]

private noncomputable def alignmentBasis {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    Module.Basis (Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) ℂ E :=
  ((isSymmetric_alignmentOperator hgℂ hV hW).eigenvectorBasis rfl).toBasis.map
    (CompactSliceSpace.equiv hgℂ hW).symm

private noncomputable def alignmentEigenval {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW)) → ℝ :=
  (isSymmetric_alignmentOperator hgℂ hV hW).eigenvalues rfl

private lemma apply_alignmentBasis {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentBasis hgℂ hV hW i)) =
      (alignmentEigenval hgℂ hV hW i : ℂ) • alignmentBasis hgℂ hV hW i := by
  let hsym := isSymmetric_alignmentOperator hgℂ hV hW
  let b₀ := hsym.eigenvectorBasis rfl
  have hi : alignmentOperator hgℂ hV hW (b₀ i) = (alignmentEigenval hgℂ hV hW i : ℂ) • b₀ i :=
    hsym.apply_eigenvectorBasis rfl i
  have hb : alignmentBasis hgℂ hV hW i = (b₀ i).val :=
    CompactSliceSpace.equiv_symm_apply (b₀ i)
  have hi' := congrArg CompactSliceSpace.val hi
  rw [alignmentOperator_val, CompactSliceSpace.val_smul] at hi'
  rw [hb, hi']

private lemma alignmentEigenval_ne_zero {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    alignmentEigenval hgℂ hV hW i ≠ 0 := by
  intro h0
  have h := apply_alignmentBasis hgℂ hV hW i
  rw [h0, Complex.ofReal_zero, zero_smul] at h
  have hzero : alignmentBasis hgℂ hV hW i = 0 := by
    have hτ := congrArg (conjugation hW.isRealSlice.isMaximalTotallyReal)
      (congrArg (conjugation hV.isMaximalTotallyReal) h)
    simpa [conjugation_conjugation hV.isMaximalTotallyReal,
      conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal] using hτ
  exact (alignmentBasis hgℂ hV hW).ne_zero i hzero

/-- **Hermitian spectral alignment power** `P^t = |σ ∘ τ|^t : E ≃ₗ[ℂ] E` (`t : ℝ`). -/
noncomputable def alignmentPower {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (t : ℝ) : E ≃ₗ[ℂ] E :=
  diagLinearEquiv (alignmentBasis hgℂ hV hW)
    (fun i ↦ ((|alignmentEigenval hgℂ hV hW i| ^ t : ℝ) : ℂ))
    fun i ↦ Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)) t).ne'

/-- **Hermitian spectral sign involution** `J = sign(σ ∘ τ) : E ≃ₗ[ℂ] E`. -/
noncomputable def alignmentSign {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) : E ≃ₗ[ℂ] E :=
  diagLinearEquiv (alignmentBasis hgℂ hV hW)
    (fun i ↦ ((Real.sign (alignmentEigenval hgℂ hV hW i) : ℝ) : ℂ))
    fun i ↦ Complex.ofReal_ne_zero.mpr
      (Real.sign_eq_zero_iff.not.mpr (alignmentEigenval_ne_zero hgℂ hV hW i))

private lemma alignmentPower_apply_basis {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (t : ℝ)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    alignmentPower hgℂ hV hW t (alignmentBasis hgℂ hV hW i) =
      ((|alignmentEigenval hgℂ hV hW i| ^ t : ℝ) : ℂ) • alignmentBasis hgℂ hV hW i :=
  diagLinearEquiv_apply_basis _ _ _ i

private lemma alignmentSign_apply_basis {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    alignmentSign hgℂ hV hW (alignmentBasis hgℂ hV hW i) =
      ((Real.sign (alignmentEigenval hgℂ hV hW i) : ℝ) : ℂ) • alignmentBasis hgℂ hV hW i :=
  diagLinearEquiv_apply_basis _ _ _ i

@[simp]
theorem alignmentPower_zero {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    alignmentPower hgℂ hV hW 0 = LinearEquiv.refl ℂ E := by
  simp only [alignmentPower, Real.rpow_zero, Complex.ofReal_one]
  exact diagLinearEquiv_one _ _

/-- One-parameter group law `alignmentPower (s + t) = alignmentPower s ≪≫ₗ alignmentPower t`. -/
theorem alignmentPower_add {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (s t : ℝ) :
    alignmentPower hgℂ hV hW (s + t) =
      (alignmentPower hgℂ hV hW s).trans (alignmentPower hgℂ hV hW t) := by
  have hpow : (fun i ↦ ((|alignmentEigenval hgℂ hV hW i| ^ (s + t) : ℝ) : ℂ)) =
      fun i ↦ ((|alignmentEigenval hgℂ hV hW i| ^ s : ℝ) : ℂ) *
        ((|alignmentEigenval hgℂ hV hW i| ^ t : ℝ) : ℂ) := by
    funext i; norm_cast
    exact Real.rpow_add (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)) s t
  simp only [alignmentPower, hpow]
  exact diagLinearEquiv_mul _ _ _ _

@[simp]
theorem alignmentPower_symm {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (t : ℝ) :
    (alignmentPower hgℂ hV hW t).symm = alignmentPower hgℂ hV hW (-t) := by
  have hinv : (fun i ↦ (((|alignmentEigenval hgℂ hV hW i| ^ t : ℝ) : ℂ))⁻¹) =
      fun i ↦ ((|alignmentEigenval hgℂ hV hW i| ^ (-t) : ℝ) : ℂ) := by
    funext i
    rw [← Complex.ofReal_inv, Real.rpow_neg (abs_nonneg _), Complex.ofReal_inv]
  have hd := diagLinearEquiv_symm (alignmentBasis hgℂ hV hW)
    (fun i ↦ Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)) t).ne')
    (fun i ↦ inv_ne_zero <| Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)) t).ne')
  refine hd.trans ?_
  simp only [alignmentPower, hinv]

/-- Polar decomposition `alignmentPower 1 (alignmentSign z) = σ (τ z)`. -/
theorem alignmentPower_one_alignmentSign_eq {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (z : E) :
    alignmentPower hgℂ hV hW 1 (alignmentSign hgℂ hV hW z) =
      conjugation hV.isMaximalTotallyReal
        (conjugation hW.isRealSlice.isMaximalTotallyReal z) := by
  let b := alignmentBasis hgℂ hV hW
  have hbasis : ∀ i, alignmentPower hgℂ hV hW 1 (alignmentSign hgℂ hV hW (b i)) =
      conjugation hV.isMaximalTotallyReal
        (conjugation hW.isRealSlice.isMaximalTotallyReal (b i)) := fun i ↦ by
    rw [alignmentSign_apply_basis, map_smul, alignmentPower_apply_basis, smul_smul,
      apply_alignmentBasis]
    congr 1
    norm_cast
    rw [pow_one]
    rcases lt_trichotomy (alignmentEigenval hgℂ hV hW i) 0 with hlt | h0 | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [h0]; simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, map_smulₛₗ, hbasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.conj_conj]

private lemma alignmentBasis_mul_eigenval_eq_one {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {i j : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))}
    (hne : gℂ (alignmentBasis hgℂ hV hW i) (alignmentBasis hgℂ hV hW j) ≠ 0) :
    alignmentEigenval hgℂ hV hW i * alignmentEigenval hgℂ hV hW j = 1 := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  let σ := conjugation hV.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  have hN : gℂ (σ (τ (b i))) (σ (τ (b j))) = gℂ (b i) (b j) := by
    have h1 := hV.apply_conjugation (τ (b i)) (τ (b j))
    have h2 := hW.isRealSlice.apply_conjugation (b i) (b j)
    change gℂ (σ (τ (b i))) (σ (τ (b j))) = star (gℂ (τ (b i)) (τ (b j))) at h1
    change gℂ (τ (b i)) (τ (b j)) = star (gℂ (b i) (b j)) at h2
    rw [h1, h2, star_star]
  rw [show σ (τ (b i)) = (μ i : ℂ) • b i from apply_alignmentBasis hgℂ hV hW i,
    show σ (τ (b j)) = (μ j : ℂ) • b j from apply_alignmentBasis hgℂ hV hW j,
    smul_left, smul_right] at hN
  have hC : (μ i : ℂ) * (μ j : ℂ) = 1 := mul_right_cancel₀ hne (by simpa [mul_assoc] using hN)
  exact_mod_cast hC

/-- **Orthogonal group preservation**: `alignmentPower t` preserves `gℂ` for all `t : ℝ`. -/
theorem apply_alignmentPower_apply {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (t : ℝ) (z w : E) :
    gℂ (alignmentPower hgℂ hV hW t z) (alignmentPower hgℂ hV hW t w) = gℂ z w := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  have hbasis : ∀ i j, gℂ (alignmentPower hgℂ hV hW t (b i)) (alignmentPower hgℂ hV hW t (b j)) =
      gℂ (b i) (b j) := fun i j ↦ by
    rw [alignmentPower_apply_basis, alignmentPower_apply_basis, smul_left, smul_right]
    by_cases h0 : gℂ (b i) (b j) = 0
    · rw [h0, mul_zero, mul_zero]
    · have hprod := alignmentBasis_mul_eigenval_eq_one hgℂ hV hW h0
      have habs : |μ i| * |μ j| = 1 := by rw [← abs_mul, hprod, abs_one]
      rw [← mul_assoc]
      have hpow : (((|μ i| ^ t : ℝ) : ℂ) * ((|μ j| ^ t : ℝ) : ℂ)) = 1 := by
        norm_cast
        rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), habs, Real.one_rpow]
      rw [hpow, one_mul]
  conv_lhs => rw [← b.sum_repr z, ← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr z, ← b.sum_repr w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]

/-- Membership of `alignmentPower t` in `gℂ.isometryGroup`. -/
theorem alignmentPower_mem_isometryGroup {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (t : ℝ) :
    alignmentPower hgℂ hV hW t ∈ gℂ.isometryGroup :=
  mem_isometryGroup_iff.mpr (apply_alignmentPower_apply hgℂ hV hW t)

/-- Membership of `alignmentSign` in `gℂ.isometryGroup`. -/
theorem alignmentSign_mem_isometryGroup {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    alignmentSign hgℂ hV hW ∈ gℂ.isometryGroup := by
  rw [mem_isometryGroup_iff]
  intro z w
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  have hbasis : ∀ i j, gℂ (alignmentSign hgℂ hV hW (b i)) (alignmentSign hgℂ hV hW (b j)) =
      gℂ (b i) (b j) := fun i j ↦ by
    rw [alignmentSign_apply_basis, alignmentSign_apply_basis, smul_left, smul_right]
    by_cases h0 : gℂ (b i) (b j) = 0
    · rw [h0, mul_zero, mul_zero]
    · have hprod := alignmentBasis_mul_eigenval_eq_one hgℂ hV hW h0
      have hsgn : Real.sign (μ i) * Real.sign (μ j) = 1 := by
        rcases lt_trichotomy (μ i) 0 with hi | hi | hi
        · have hj : μ j < 0 := by nlinarith
          rw [Real.sign_of_neg hi, Real.sign_of_neg hj]; norm_num
        · exact absurd hi (alignmentEigenval_ne_zero hgℂ hV hW i)
        · have hj : 0 < μ j := by nlinarith
          rw [Real.sign_of_pos hi, Real.sign_of_pos hj]; norm_num
      rw [← mul_assoc]
      have hC : ((Real.sign (μ i) : ℝ) : ℂ) * ((Real.sign (μ j) : ℝ) : ℂ) = 1 := by norm_cast
      rw [hC, one_mul]
  conv_lhs => rw [← b.sum_repr z, ← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr z, ← b.sum_repr w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]

@[simp]
theorem alignmentSign_apply_apply {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (z : E) :
    alignmentSign hgℂ hV hW (alignmentSign hgℂ hV hW z) = z := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  have hbasis : ∀ i, alignmentSign hgℂ hV hW (alignmentSign hgℂ hV hW (b i)) = b i := fun i ↦ by
    rw [alignmentSign_apply_basis, map_smul, alignmentSign_apply_basis, smul_smul]
    have hsq : Real.sign (μ i) * Real.sign (μ i) = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero (μ i) (alignmentEigenval_ne_zero hgℂ hV hW i) with
          h | h <;> rw [h] <;> norm_num
    have hC : ((Real.sign (μ i) : ℝ) : ℂ) * ((Real.sign (μ i) : ℝ) : ℂ) = 1 := by norm_cast
    rw [hC, one_smul]
  conv_lhs => rw [← b.sum_repr z]
  conv_rhs => rw [← b.sum_repr z]
  simp only [map_sum, map_smul, hbasis]

private lemma alignment_conj_eigen {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal
        (conjugation hV.isMaximalTotallyReal (alignmentBasis hgℂ hV hW i))) =
      (((alignmentEigenval hgℂ hV hW i)⁻¹ : ℝ) : ℂ) •
        conjugation hV.isMaximalTotallyReal (alignmentBasis hgℂ hV hW i) := by
  let σ := conjugation hV.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  let μ := alignmentEigenval hgℂ hV hW i
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)
  have h1 : σ (τ (σ (σ (τ (alignmentBasis hgℂ hV hW i))))) =
      σ (alignmentBasis hgℂ hV hW i) := by
    simp only [σ, τ, conjugation_conjugation hV.isMaximalTotallyReal,
      conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal]
  change σ (τ (σ (σ (τ (alignmentBasis hgℂ hV hW i))))) = σ (alignmentBasis hgℂ hV hW i) at h1
  rw [show σ (τ (alignmentBasis hgℂ hV hW i)) = (μ : ℂ) • alignmentBasis hgℂ hV hW i from
    apply_alignmentBasis hgℂ hV hW i, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal] at h1
  simpa [Complex.ofReal_inv] using ((inv_smul_eq_iff₀ hμ0).mpr h1.symm).symm

private lemma alignment_conjW_eigen {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal
        (conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentBasis hgℂ hV hW i))) =
      (((alignmentEigenval hgℂ hV hW i)⁻¹ : ℝ) : ℂ) •
        conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentBasis hgℂ hV hW i) := by
  let σ := conjugation hV.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  let μ := alignmentEigenval hgℂ hV hW i
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)
  have hst := apply_alignmentBasis hgℂ hV hW i
  have h1 := congrArg σ hst
  change σ (σ (τ (alignmentBasis hgℂ hV hW i))) =
    σ ((μ : ℂ) • alignmentBasis hgℂ hV hW i) at h1
  rw [conjugation_conjugation hV.isMaximalTotallyReal, map_smulₛₗ, Complex.conj_ofReal] at h1
  have h2 : σ (alignmentBasis hgℂ hV hW i) =
      (((μ)⁻¹ : ℝ) : ℂ) • τ (alignmentBasis hgℂ hV hW i) := by
    rw [Complex.ofReal_inv]
    exact ((inv_smul_eq_iff₀ hμ0).mpr h1).symm
  rw [conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal]
  exact h2

private lemma alignmentDiag_apply_of_eigen {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {d : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW)) → ℂ} (hd : ∀ i, d i ≠ 0)
    (f : ℝ → ℂ) (hdf : ∀ i, d i = f (alignmentEigenval hgℂ hV hW i))
    {w : E} {α : ℝ}
    (hw : conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal w) = (α : ℂ) • w) :
    diagLinearEquiv (alignmentBasis hgℂ hV hW) d hd w = f α • w := by
  let N_alg : E →ₗ[ℂ] E := (alignmentPower hgℂ hV hW 1).toLinearMap.comp
    (alignmentSign hgℂ hV hW).toLinearMap
  have hN_apply : ∀ u, N_alg u = conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal u) := fun u ↦
    alignmentPower_one_alignmentSign_eq hgℂ hV hW u
  exact diagLinearEquiv_apply_of_eigen (𝕜 := ℂ) (M := E)
    (ι := Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) (τ := ℝ) (N := N_alg)
    (alignmentBasis hgℂ hV hW) (μ := alignmentEigenval hgℂ hV hW) (fun r : ℝ ↦ (r : ℂ))
    (fun k ↦ (hN_apply _).trans (apply_alignmentBasis hgℂ hV hW k))
    Complex.ofReal_injective hd f hdf (w := w) (α := α) ((hN_apply w).trans hw)

/-- Dihedral intertwining: `σ (P^t z) = P^{-t} (σ z)`. -/
theorem conjugation_alignmentPower_left {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (t : ℝ) (z : E) :
    conjugation hV.isMaximalTotallyReal (alignmentPower hgℂ hV hW t z) =
      alignmentPower hgℂ hV hW (-t) (conjugation hV.isMaximalTotallyReal z) := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  have hbasis : ∀ i, conjugation hV.isMaximalTotallyReal (alignmentPower hgℂ hV hW t (b i)) =
      alignmentPower hgℂ hV hW (-t) (conjugation hV.isMaximalTotallyReal (b i)) := fun i ↦ by
    have hdiag := alignmentDiag_apply_of_eigen hgℂ hV hW
      (fun k ↦ Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW k)) (-t)).ne')
      (fun r ↦ ((|r| ^ (-t) : ℝ) : ℂ)) (fun _ ↦ rfl) (alignment_conj_eigen hgℂ hV hW i)
    have hrpow : (|μ i| ^ t : ℝ) = |((μ i)⁻¹)| ^ (-t) := by
      rw [abs_inv, Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _), inv_inv]
    rw [alignmentPower_apply_basis, map_smulₛₗ, Complex.conj_ofReal, hrpow]
    exact hdiag.symm
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, map_smulₛₗ, hbasis]

/-- Dihedral intertwining: `τ (P^t z) = P^{-t} (τ z)`. -/
theorem conjugation_alignmentPower_right {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (t : ℝ) (z : E) :
    conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentPower hgℂ hV hW t z) =
      alignmentPower hgℂ hV hW (-t) (conjugation hW.isRealSlice.isMaximalTotallyReal z) := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  have hbasis : ∀ i,
      conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentPower hgℂ hV hW t (b i)) =
        alignmentPower hgℂ hV hW (-t)
          (conjugation hW.isRealSlice.isMaximalTotallyReal (b i)) := fun i ↦ by
    have hdiag := alignmentDiag_apply_of_eigen hgℂ hV hW
      (fun k ↦ Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW k)) (-t)).ne')
      (fun r ↦ ((|r| ^ (-t) : ℝ) : ℂ)) (fun _ ↦ rfl) (alignment_conjW_eigen hgℂ hV hW i)
    have hrpow : (|μ i| ^ t : ℝ) = |((μ i)⁻¹)| ^ (-t) := by
      rw [abs_inv, Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _), inv_inv]
    rw [alignmentPower_apply_basis, map_smulₛₗ, Complex.conj_ofReal, hrpow]
    exact hdiag.symm
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, map_smulₛₗ, hbasis]

/-- `alignmentSign` commutes with `σ` (and hence preserves `V`). -/
theorem conjugation_alignmentSign_left {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (z : E) :
    conjugation hV.isMaximalTotallyReal (alignmentSign hgℂ hV hW z) =
      alignmentSign hgℂ hV hW (conjugation hV.isMaximalTotallyReal z) := by
  let b := alignmentBasis hgℂ hV hW
  have hbasis : ∀ i, conjugation hV.isMaximalTotallyReal (alignmentSign hgℂ hV hW (b i)) =
      alignmentSign hgℂ hV hW (conjugation hV.isMaximalTotallyReal (b i)) := fun i ↦ by
    have hdiag := alignmentDiag_apply_of_eigen hgℂ hV hW
      (fun k ↦ Complex.ofReal_ne_zero.mpr
        (Real.sign_eq_zero_iff.not.mpr (alignmentEigenval_ne_zero hgℂ hV hW k)))
      (fun r ↦ ((Real.sign r : ℝ) : ℂ)) (fun _ ↦ rfl) (alignment_conj_eigen hgℂ hV hW i)
    rw [alignmentSign_apply_basis, map_smulₛₗ, Complex.conj_ofReal, ← Real.sign_inv]
    exact hdiag.symm
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, map_smulₛₗ, hbasis]

/-- `alignmentSign` commutes with `τ` (and hence preserves `W`). -/
theorem conjugation_alignmentSign_right {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (z : E) :
    conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentSign hgℂ hV hW z) =
      alignmentSign hgℂ hV hW (conjugation hW.isRealSlice.isMaximalTotallyReal z) := by
  let b := alignmentBasis hgℂ hV hW
  have hbasis : ∀ i,
      conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentSign hgℂ hV hW (b i)) =
        alignmentSign hgℂ hV hW (conjugation hW.isRealSlice.isMaximalTotallyReal (b i)) :=
    fun i ↦ by
    have hdiag := alignmentDiag_apply_of_eigen hgℂ hV hW
      (fun k ↦ Complex.ofReal_ne_zero.mpr
        (Real.sign_eq_zero_iff.not.mpr (alignmentEigenval_ne_zero hgℂ hV hW k)))
      (fun r ↦ ((Real.sign r : ℝ) : ℂ)) (fun _ ↦ rfl) (alignment_conjW_eigen hgℂ hV hW i)
    rw [alignmentSign_apply_basis, map_smulₛₗ, Complex.conj_ofReal, ← Real.sign_inv]
    exact hdiag.symm
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, map_smulₛₗ, hbasis]

/-- Cross-conjugation relation `τ (J z) = P^{-1} (σ z)`. -/
theorem conjugation_right_alignmentSign_eq {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (z : E) :
    conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentSign hgℂ hV hW z) =
      alignmentPower hgℂ hV hW (-1) (conjugation hV.isMaximalTotallyReal z) := by
  let J := alignmentSign hgℂ hV hW
  have hNJ : ∀ u, conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal u) =
      alignmentPower hgℂ hV hW 1 (J u) :=
    fun u ↦ (alignmentPower_one_alignmentSign_eq hgℂ hV hW u).symm
  have hτ : conjugation hW.isRealSlice.isMaximalTotallyReal (J z) =
      conjugation hV.isMaximalTotallyReal
        (alignmentPower hgℂ hV hW 1 (J (J z))) := by
    rw [← hNJ (J z), conjugation_conjugation hV.isMaximalTotallyReal]
  rw [alignmentSign_apply_apply hgℂ hV hW z, conjugation_alignmentPower_left] at hτ
  exact hτ

/-- `alignmentSign` maps `V` into `V`. -/
theorem alignmentSign_preserves_realSlice {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {x : E} (hx : x ∈ V) : alignmentSign hgℂ hV hW x ∈ V := by
  rw [← conjugation_eq_self_iff hV.isMaximalTotallyReal,
    conjugation_alignmentSign_left hgℂ hV hW,
    conjugation_apply_of_mem hV.isMaximalTotallyReal hx]

/-- **Induced Cartan involution on `V`**: restricting `alignmentSign` to `V` produces a Cartan
involution of `(V, gℂ.realSliceForm V)`. -/
noncomputable def alignmentCartanInvolution {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) :
    V →ₗ[ℝ] V :=
  ((alignmentSign hgℂ hV hW).toLinearMap.restrictScalars ℝ).restrict
    fun _ hx ↦ alignmentSign_preserves_realSlice hgℂ hV hW hx

@[simp, grind =]
theorem coe_alignmentCartanInvolution_apply {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W) (x : V) :
    (alignmentCartanInvolution hgℂ hV hW x : E) = alignmentSign hgℂ hV hW x.1 := by rfl

/-- `alignmentCartanInvolution` is a Cartan involution of `(V, gℂ.realSliceForm V)`. -/
theorem isCartanInvolution_alignmentCartanInvolution {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V)
    (hW : gℂ.IsCompactRealSlice W) :
    (gℂ.realSliceForm V).IsCartanInvolution (alignmentCartanInvolution hgℂ hV hW) := by
  rw [isCartanInvolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext x; exact alignmentSign_apply_apply hgℂ hV hW x.1
  · refine ⟨fun x y ↦ ?_⟩
    rw [compRight_apply, compRight_apply, realSliceForm_apply, realSliceForm_apply]
    have hxy := alignmentSign_mem_isometryGroup hgℂ hV hW
    rw [mem_isometryGroup_iff] at hxy
    have hs := hxy (alignmentSign hgℂ hV hW x.1) y.1
    rw [alignmentSign_apply_apply hgℂ hV hW x.1] at hs
    change (gℂ x.1 (alignmentSign hgℂ hV hW y.1)).re = (gℂ y.1 (alignmentSign hgℂ hV hW x.1)).re
    rw [hs, hgℂ.eq]
  · intro x hx0
    have hxV : conjugation hV.isMaximalTotallyReal x.1 = x.1 :=
      conjugation_apply_of_mem hV.isMaximalTotallyReal x.2
    have hτJx : conjugation hW.isRealSlice.isMaximalTotallyReal (alignmentSign hgℂ hV hW x.1) =
        alignmentPower hgℂ hV hW (-1) x.1 := by
      rw [conjugation_right_alignmentSign_eq hgℂ hV hW, hxV]
    let y : E := alignmentPower hgℂ hV hW (-1 / 2 : ℝ) x.1
    have hy0 : y ≠ 0 := fun hy ↦ hx0 <| Subtype.ext <|
      (alignmentPower hgℂ hV hW (-1 / 2 : ℝ)).injective (hy.trans (map_zero _).symm)
    have hpair : gℂ x.1 (alignmentSign hgℂ hV hW x.1) =
        gℂ (conjugation hW.isRealSlice.isMaximalTotallyReal y) y := by
      have hP := apply_alignmentPower_apply hgℂ hV hW (1 / 2 : ℝ)
        (conjugation hW.isRealSlice.isMaximalTotallyReal y) y
      rw [← hP]
      have hy_right : alignmentPower hgℂ hV hW (1 / 2 : ℝ) y = x.1 := by
        change alignmentPower hgℂ hV hW (1 / 2 : ℝ)
          (alignmentPower hgℂ hV hW (-1 / 2 : ℝ) x.1) = x.1
        rw [← LinearEquiv.trans_apply, ← alignmentPower_add hgℂ hV hW (-1 / 2 : ℝ) (1 / 2 : ℝ)]
        have hsum : (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by ring
        rw [hsum, alignmentPower_zero, LinearEquiv.refl_apply]
      have hy_left : alignmentPower hgℂ hV hW (1 / 2 : ℝ)
          (conjugation hW.isRealSlice.isMaximalTotallyReal y) =
          alignmentSign hgℂ hV hW x.1 := by
        change alignmentPower hgℂ hV hW (1 / 2 : ℝ)
          (conjugation hW.isRealSlice.isMaximalTotallyReal
            (alignmentPower hgℂ hV hW (-1 / 2 : ℝ) x.1)) = _
        rw [conjugation_alignmentPower_right hgℂ hV hW (-1 / 2 : ℝ) x.1]
        have hneg : -(-1 / 2 : ℝ) = (1 / 2 : ℝ) := by ring
        rw [hneg, ← LinearEquiv.trans_apply,
          ← alignmentPower_add hgℂ hV hW (1 / 2 : ℝ) (1 / 2 : ℝ)]
        have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by ring
        rw [hhalf]
        have hneg1 : alignmentPower hgℂ hV hW 1
            (conjugation hW.isRealSlice.isMaximalTotallyReal x.1) =
            conjugation hW.isRealSlice.isMaximalTotallyReal
              (alignmentPower hgℂ hV hW (-1) x.1) := by
          rw [conjugation_alignmentPower_right hgℂ hV hW (-1) x.1, neg_neg]
        rw [hneg1, ← hτJx, conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal]
      rw [hy_left, hy_right, hgℂ.eq]
    rw [LinearMap.BilinMap.toQuadraticMap_apply, compRight_apply, realSliceForm_apply,
      coe_alignmentCartanInvolution_apply, hpair, ← hermitianSesqForm_apply]
    exact hW.re_hermitianSesqForm_self_pos hgℂ hy0

/-- **Alignment conjugating `V` into compatibility with `W`**:
`P^{-1/2} (V)` and `W` are compatible real forms (`gℂ.IsRealSlice (P^{-1/2}(V))`). -/
theorem alignmentPower_neg_half_isRealSlice_and_compatible {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V)
    (hW : gℂ.IsCompactRealSlice W) :
    let P := alignmentPower hgℂ hV hW (-1 / 2 : ℝ)
    let V' := V.map (P.toLinearMap.restrictScalars ℝ)
    gℂ.IsRealSlice V' ∧ Submodule.AreCompatibleRealForms V' W := by
  let P := alignmentPower hgℂ hV hW (-1 / 2 : ℝ)
  let V' := V.map (P.toLinearMap.restrictScalars ℝ)
  have hV' : gℂ.IsRealSlice V' :=
    hV.map_linearEquiv P fun z w ↦ apply_alignmentPower_apply hgℂ hV hW (-1 / 2 : ℝ) z w
  refine ⟨hV', ?_⟩
  rw [hV'.isMaximalTotallyReal.areCompatibleRealForms_iff_mapsTo
    hW.isRealSlice.isMaximalTotallyReal]
  intro w hw
  have hconjV' : ∀ z, conjugation hV'.isMaximalTotallyReal z =
      P (conjugation hV.isMaximalTotallyReal (P.symm z)) := fun z ↦
    LinearMap.congr_fun (conjugation_map_linearEquiv hV.isMaximalTotallyReal P) z
  rw [hconjV']
  have hcomm : P (conjugation hV.isMaximalTotallyReal (P.symm w)) =
      alignmentSign hgℂ hV hW w := by
    have hsymm : P.symm w = alignmentPower hgℂ hV hW (1 / 2 : ℝ) w := by
      change (alignmentPower hgℂ hV hW (-1 / 2 : ℝ)).symm w = _
      rw [alignmentPower_symm, show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) from by ring]
    rw [hsymm, conjugation_alignmentPower_left]
    change (alignmentPower hgℂ hV hW (-1 / 2 : ℝ))
      ((alignmentPower hgℂ hV hW (-(1 / 2 : ℝ))) (conjugation hV.isMaximalTotallyReal w)) = _
    have hneg : -(1 / 2 : ℝ) = (-1 / 2 : ℝ) := by ring
    rw [hneg, ← LinearEquiv.trans_apply,
      ← alignmentPower_add hgℂ hV hW (-1 / 2 : ℝ) (-1 / 2 : ℝ)]
    have hsum : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 := by ring
    rw [hsum]
    have hτw : conjugation hW.isRealSlice.isMaximalTotallyReal w = w :=
      conjugation_apply_of_mem hW.isRealSlice.isMaximalTotallyReal hw
    have hJ : alignmentSign hgℂ hV hW w =
        alignmentPower hgℂ hV hW (-1)
          (conjugation hV.isMaximalTotallyReal
            (conjugation hW.isRealSlice.isMaximalTotallyReal w)) := by
      rw [← alignmentPower_one_alignmentSign_eq hgℂ hV hW w, ← alignmentPower_symm,
        LinearEquiv.symm_apply_apply]
    rw [hτw] at hJ
    exact hJ.symm
  rw [hcomm, ← conjugation_eq_self_iff hW.isRealSlice.isMaximalTotallyReal,
    conjugation_alignmentSign_right hgℂ hV hW,
    conjugation_apply_of_mem hW.isRealSlice.isMaximalTotallyReal hw]

/-- **Symmetric alignment**: `P^{1/2}(W)` is a compact real slice compatible with `V`. -/
theorem alignmentPower_half_isCompactRealSlice_and_compatible {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V)
    (hW : gℂ.IsCompactRealSlice W) :
    let Q := alignmentPower hgℂ hV hW (1 / 2 : ℝ)
    let W' := W.map (Q.toLinearMap.restrictScalars ℝ)
    gℂ.IsCompactRealSlice W' ∧ Submodule.AreCompatibleRealForms V W' := by
  let Q := alignmentPower hgℂ hV hW (1 / 2 : ℝ)
  let W' := W.map (Q.toLinearMap.restrictScalars ℝ)
  have hW' : gℂ.IsCompactRealSlice W' :=
    hW.map_linearEquiv Q fun z w ↦ apply_alignmentPower_apply hgℂ hV hW (1 / 2 : ℝ) z w
  refine ⟨hW', ?_⟩
  rw [hV.isMaximalTotallyReal.areCompatibleRealForms_iff_mapsTo
    hW'.isRealSlice.isMaximalTotallyReal]
  rintro _ ⟨w, hw, rfl⟩
  change conjugation hV.isMaximalTotallyReal (Q w) ∈ W'
  rw [conjugation_alignmentPower_left hgℂ hV hW (1 / 2 : ℝ) w]
  have hσw : conjugation hV.isMaximalTotallyReal w =
      alignmentPower hgℂ hV hW 1 (alignmentSign hgℂ hV hW w) := by
    rw [alignmentPower_one_alignmentSign_eq hgℂ hV hW w,
      conjugation_apply_of_mem hW.isRealSlice.isMaximalTotallyReal hw]
  rw [hσw]
  change (alignmentPower hgℂ hV hW (-(1 / 2 : ℝ)))
    (alignmentPower hgℂ hV hW 1 (alignmentSign hgℂ hV hW w)) ∈ W'
  rw [← LinearEquiv.trans_apply, ← alignmentPower_add hgℂ hV hW 1 (-(1 / 2 : ℝ))]
  have hsum : (1 : ℝ) + -(1 / 2 : ℝ) = (1 / 2 : ℝ) := by ring
  rw [hsum]
  refine ⟨alignmentSign hgℂ hV hW w, ?_, rfl⟩
  change alignmentSign hgℂ hV hW w ∈ W
  rw [← conjugation_eq_self_iff hW.isRealSlice.isMaximalTotallyReal,
    conjugation_alignmentSign_right hgℂ hV hW,
    conjugation_apply_of_mem hW.isRealSlice.isMaximalTotallyReal hw]

private lemma dualMap_symm_alignmentPower_apply_dualBasis {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V)
    (hW : gℂ.IsCompactRealSlice W) (t : ℝ)
    (i : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    (alignmentPower hgℂ hV hW t).dualMap.symm ((alignmentBasis hgℂ hV hW).dualBasis i) =
      ((|alignmentEigenval hgℂ hV hW i| ^ (-t) : ℝ) : ℂ) •
        (alignmentBasis hgℂ hV hW).dualBasis i := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  refine b.ext fun j ↦ ?_
  rw [LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply, LinearMap.smul_apply, smul_eq_mul,
    b.dualBasis_apply_self]
  change (b.dualBasis i) ((alignmentPower hgℂ hV hW t).symm (b j)) = _
  rw [alignmentPower_symm, alignmentPower_apply_basis, map_smul, smul_eq_mul,
    b.dualBasis_apply_self]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, eq_comm]

private lemma mixedTensorAut_alignmentPower_dualBasis {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V)
    (hW : gℂ.IsCompactRealSlice W) (k m : ℕ) (t : ℝ)
    (p : Fin k → Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW)))
    (q : Fin m → Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    TensorProduct.mixedAut (alignmentPower hgℂ hV hW t) k m
      ((PiTensorProduct.tprod ℂ fun a ↦ alignmentBasis hgℂ hV hW (p a)) ⊗ₜ[ℂ]
        (PiTensorProduct.tprod ℂ fun b ↦ (alignmentBasis hgℂ hV hW).dualBasis (q b))) =
      ((((∏ a, |alignmentEigenval hgℂ hV hW (p a)| ^ t) *
          (∏ b, |alignmentEigenval hgℂ hV hW (q b)| ^ (-t)) : ℝ) : ℂ)) •
        ((PiTensorProduct.tprod ℂ fun a ↦ alignmentBasis hgℂ hV hW (p a)) ⊗ₜ[ℂ]
          (PiTensorProduct.tprod ℂ fun b ↦ (alignmentBasis hgℂ hV hW).dualBasis (q b))) := by
  rw [TensorProduct.mixedAut_tmul]
  simp only [alignmentPower_apply_basis, dualMap_symm_alignmentPower_apply_dualBasis]
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul]
  congr 1; push_cast; rfl

private lemma mixedTensorConj_comp_tprod {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (k m : ℕ)
    (p : Fin k → Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW)))
    (q : Fin m → Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m
      (TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m
        ((PiTensorProduct.tprod ℂ fun a ↦ alignmentBasis hgℂ hV hW (p a)) ⊗ₜ[ℂ]
          (PiTensorProduct.tprod ℂ fun b ↦ (alignmentBasis hgℂ hV hW).dualBasis (q b)))) =
      ((((∏ a, alignmentEigenval hgℂ hV hW (p a)) *
          (∏ b, (alignmentEigenval hgℂ hV hW (q b))⁻¹) : ℝ) : ℂ)) •
        ((PiTensorProduct.tprod ℂ fun a ↦ alignmentBasis hgℂ hV hW (p a)) ⊗ₜ[ℂ]
          (PiTensorProduct.tprod ℂ fun b ↦ (alignmentBasis hgℂ hV hW).dualBasis (q b))) := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  let σ := conjugation hV.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  have hdual : ∀ j, Module.Dual.conjMap σ (Module.Dual.conjMap τ (b.dualBasis j)) =
      (((μ j)⁻¹ : ℝ) : ℂ) • b.dualBasis j := fun j ↦ by
    refine b.ext fun l ↦ ?_
    simp only [Module.Dual.conjMap_apply, LinearMap.smul_apply, smul_eq_mul, Complex.conj_conj]
    have hτσ : τ (σ (b l)) = ((μ l : ℂ)⁻¹) • b l := by
      have h0 : (μ l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alignmentEigenval_ne_zero hgℂ hV hW l)
      have hst := apply_alignmentBasis hgℂ hV hW l
      have hτ1 := congrArg σ hst
      change σ (σ (τ (b l))) = σ ((μ l : ℂ) • b l) at hτ1
      rw [conjugation_conjugation hV.isMaximalTotallyReal, map_smulₛₗ, Complex.conj_ofReal] at hτ1
      have hτ2 := congrArg τ hτ1
      change τ (τ (b l)) = τ ((μ l : ℂ) • σ (b l)) at hτ2
      rw [conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal, map_smulₛₗ,
        Complex.conj_ofReal] at hτ2
      exact ((inv_smul_eq_iff₀ h0).mpr hτ2).symm
    rw [hτσ, map_smul, smul_eq_mul]
    have hb₁ := b.dualBasis_apply_self j l
    change b.dualBasis j (b l) = _ at hb₁
    rw [hb₁, Complex.ofReal_inv]
    by_cases hjl : l = j
    · subst hjl; simp
    · simp [hjl]
  rw [TensorProduct.mixedConj_tmul, TensorProduct.mixedConj_tmul]
  have h1 : (fun i ↦ σ (τ (b (p i)))) = fun i ↦ (μ (p i) : ℂ) • b (p i) :=
    funext fun i ↦ apply_alignmentBasis hgℂ hV hW (p i)
  have h2 : (fun j ↦ Module.Dual.conjMap σ (Module.Dual.conjMap τ (b.dualBasis (q j)))) =
      fun j ↦ (((μ (q j))⁻¹ : ℝ) : ℂ) • b.dualBasis (q j) :=
    funext fun j ↦ hdual (q j)
  rw [h1, h2, MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  congr 1; push_cast; rfl

/-- **Mixed-tensor preservation under `alignmentPower t`** for any `(k, m)` mixed tensor fixed by
both `TensorProduct.mixedConj σ` and `TensorProduct.mixedConj τ`. -/
theorem alignmentPower_mixedTensorAut {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {k m : ℕ} (T : (⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E))
    (hTV : TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m T = T)
    (hTW : TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m T = T)
    (t : ℝ) :
    TensorProduct.mixedAut (alignmentPower hgℂ hV hW t) k m T = T := by
  classical
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  let B_ten := (Basis.piTensorProduct (fun _ : Fin k ↦ b)).tensorProduct
    (Basis.piTensorProduct (fun _ : Fin m ↦ b.dualBasis))
  let eig : (Fin k → Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) ×
      (Fin m → Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) → ℝ :=
    fun pq ↦ (∏ a, μ (pq.1 a)) * (∏ b', (μ (pq.2 b'))⁻¹)
  let N_ten : ((⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) →ₗ[ℂ]
      ((⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E)) :=
    (TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m).comp
      (TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m)
  have hNT : N_ten T = (1 : ℂ) • T := by
    change TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m
      (TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m T) =
      (1 : ℂ) • T
    rw [hTW, hTV, one_smul]
  have heig_pos : ∀ pq, 0 < |eig pq| := fun pq ↦ abs_pos.mpr <| mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ alignmentEigenval_ne_zero hgℂ hV hW _)
    (Finset.prod_ne_zero_iff.mpr fun b' _ ↦ inv_ne_zero (alignmentEigenval_ne_zero hgℂ hV hW _))
  have hB_ten : ∀ pq, B_ten pq = (PiTensorProduct.tprod ℂ fun a ↦ b (pq.1 a)) ⊗ₜ[ℂ]
      (PiTensorProduct.tprod ℂ fun b' ↦ b.dualBasis (pq.2 b')) := fun pq ↦ by
    dsimp only [B_ten]
    rw [Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  have hN_basis : ∀ pq, N_ten (B_ten pq) = (eig pq : ℂ) • B_ten pq := fun pq ↦ by
    rw [hB_ten]; exact mixedTensorConj_comp_tprod hgℂ hV hW k m pq.1 pq.2
  have hPow_basis : ∀ pq, TensorProduct.mixedAut (alignmentPower hgℂ hV hW t) k m (B_ten pq) =
      ((|eig pq| ^ t : ℝ) : ℂ) • B_ten pq := fun pq ↦ by
    have hprod_rpow : ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ),
        (∀ a ∈ s, 0 ≤ f a) → (∏ a ∈ s, f a) ^ t = ∏ a ∈ s, f a ^ t := by
      intro n s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.mul_rpow (hf a (Finset.mem_cons_self a s))
            (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)),
          ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)]
    rw [hB_ten, mixedTensorAut_alignmentPower_dualBasis]
    congr 2; symm; dsimp only [eig]
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod,
      Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
      hprod_rpow _ _ (fun _ _ ↦ abs_nonneg _), hprod_rpow _ _ (fun _ _ ↦ abs_nonneg _)]
    congr 1; refine Finset.prod_congr rfl fun b' _ ↦ ?_
    rw [abs_inv, Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
  have hAut_eq : (TensorProduct.mixedAut (alignmentPower hgℂ hV hW t) k m).toLinearMap =
      (diagLinearEquiv B_ten (fun pq ↦ ((|eig pq| ^ t : ℝ) : ℂ))
        fun pq ↦ Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (heig_pos pq) t).ne').toLinearMap := by
    refine B_ten.ext fun pq ↦ ?_
    change TensorProduct.mixedAut (alignmentPower hgℂ hV hW t) k m (B_ten pq) =
      diagLinearEquiv B_ten (fun pq ↦ ((|eig pq| ^ t : ℝ) : ℂ)) _ (B_ten pq)
    rw [hPow_basis pq, diagLinearEquiv_apply_basis]
  have hdiag := diagLinearEquiv_apply_of_eigen (𝕜 := ℂ)
    (M := (⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E))
    (τ := ℝ) (N := N_ten) B_ten (μ := eig) (fun r : ℝ ↦ (r : ℂ)) hN_basis
    Complex.ofReal_injective (d := fun pq ↦ ((|eig pq| ^ t : ℝ) : ℂ))
    (fun pq ↦ Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (heig_pos pq) t).ne')
    (fun r ↦ ((|r| ^ t : ℝ) : ℂ)) (fun _ ↦ rfl) (w := T) (α := (1 : ℝ)) (by simpa using hNT)
  have hres := LinearMap.congr_fun hAut_eq T
  simp only [LinearEquiv.coe_toLinearMap] at hres
  rw [hres, hdiag]; simp

private lemma alignmentPower_one_alignmentSign_dualBasis {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    (j : Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) :
    (alignmentPower hgℂ hV hW 1).dualMap.symm
      ((alignmentSign hgℂ hV hW).dualMap.symm ((alignmentBasis hgℂ hV hW).dualBasis j)) =
      Module.Dual.conjMap (conjugation hV.isMaximalTotallyReal)
        (Module.Dual.conjMap (conjugation hW.isRealSlice.isMaximalTotallyReal)
          ((alignmentBasis hgℂ hV hW).dualBasis j)) := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  refine b.ext fun l ↦ ?_
  simp only [LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply, Module.Dual.conjMap_apply]
  change (b.dualBasis j)
    ((alignmentSign hgℂ hV hW).symm ((alignmentPower hgℂ hV hW 1).symm (b l))) = _
  have hsymm : (alignmentSign hgℂ hV hW).symm ((alignmentPower hgℂ hV hW 1).symm (b l)) =
      conjugation hW.isRealSlice.isMaximalTotallyReal
        (conjugation hV.isMaximalTotallyReal (b l)) := by
    apply (alignmentSign hgℂ hV hW).injective; apply (alignmentPower hgℂ hV hW 1).injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      alignmentPower_one_alignmentSign_eq,
      conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal,
      conjugation_conjugation hV.isMaximalTotallyReal]
  have hre : ((b.dualBasis j)
      ((alignmentSign hgℂ hV hW).symm ((alignmentPower hgℂ hV hW 1).symm (b l)))).im = 0 := by
    have hsign_symm : (alignmentSign hgℂ hV hW).symm (b l) = alignmentSign hgℂ hV hW (b l) :=
      (alignmentSign hgℂ hV hW).symm_apply_eq.mpr (alignmentSign_apply_apply hgℂ hV hW (b l)).symm
    rw [alignmentPower_symm, alignmentPower_apply_basis, map_smul, hsign_symm,
      alignmentSign_apply_basis, map_smul, map_smul, b.dualBasis_apply_self]
    by_cases hjl : j = l <;> simp [hjl, eq_comm]
  rw [hsymm] at hre ⊢
  dsimp only [b]
  exact Complex.ext (by simp) (by simp)

/-- **Mixed-tensor preservation under `alignmentSign`**: any `(k, m)` mixed tensor fixed by
both `TensorProduct.mixedConj σ` and `TensorProduct.mixedConj τ` is fixed by
`TensorProduct.mixedAut (alignmentSign hgℂ hV hW) k m`. -/
theorem alignmentSign_mixedTensorAut {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {k m : ℕ} (T : (⨂[ℂ] _ : Fin k, E) ⊗[ℂ] (⨂[ℂ] _ : Fin m, Module.Dual ℂ E))
    (hTV : TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m T = T)
    (hTW : TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m T = T) :
    TensorProduct.mixedAut (alignmentSign hgℂ hV hW) k m T = T := by
  classical
  let b := alignmentBasis hgℂ hV hW
  let B_ten := (Basis.piTensorProduct (fun _ : Fin k ↦ b)).tensorProduct
    (Basis.piTensorProduct (fun _ : Fin m ↦ b.dualBasis))
  have hlin : (TensorProduct.mixedAut (alignmentPower hgℂ hV hW 1) k m).toLinearMap.comp
      (TensorProduct.mixedAut (alignmentSign hgℂ hV hW) k m).toLinearMap =
      (TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m).comp
        (TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m) := by
    refine B_ten.ext fun pq ↦ ?_
    have hB : B_ten pq = (PiTensorProduct.tprod ℂ fun a ↦ b (pq.1 a)) ⊗ₜ[ℂ]
        (PiTensorProduct.tprod ℂ fun b' ↦ b.dualBasis (pq.2 b')) := by
      dsimp only [B_ten]
      rw [Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply,
        Basis.piTensorProduct_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hB,
      TensorProduct.mixedAut_tmul, TensorProduct.mixedConj_tmul,
      alignmentPower_one_alignmentSign_eq]
    congr 2
    funext j
    exact alignmentPower_one_alignmentSign_dualBasis hgℂ hV hW (pq.2 j)
  have hcomp := LinearMap.congr_fun hlin T
  change TensorProduct.mixedAut (alignmentPower hgℂ hV hW 1) k m
      (TensorProduct.mixedAut (alignmentSign hgℂ hV hW) k m T) =
    TensorProduct.mixedConj (conjugation hV.isMaximalTotallyReal) k m
      (TensorProduct.mixedConj (conjugation hW.isRealSlice.isMaximalTotallyReal) k m T) at hcomp
  rw [hTW, hTV] at hcomp
  nth_rw 2 [← alignmentPower_mixedTensorAut hgℂ hV hW T hTV hTW 1] at hcomp
  exact (TensorProduct.mixedAut (alignmentPower hgℂ hV hW 1) k m).injective hcomp

private lemma alignmentPower_apply_of_conj_eigen {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {w : E} {α : ℝ}
    (hw : conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal w) = (α : ℂ) • w) (t : ℝ) :
    alignmentPower hgℂ hV hW t w = ((|α| ^ t : ℝ) : ℂ) • w := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  let N_alg : E →ₗ[ℂ] E := (alignmentPower hgℂ hV hW 1).toLinearMap.comp
    (alignmentSign hgℂ hV hW).toLinearMap
  have hN_apply : ∀ u, N_alg u = conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal u) := fun u ↦
    alignmentPower_one_alignmentSign_eq hgℂ hV hW u
  have hdiag := diagLinearEquiv_apply_of_eigen (𝕜 := ℂ) (M := E)
    (ι := Fin (Module.finrank ℂ (CompactSliceSpace hgℂ hW))) (τ := ℝ) (N := N_alg) b
    (μ := μ) (fun r : ℝ ↦ (r : ℂ))
    (fun k ↦ by rw [hN_apply]; exact apply_alignmentBasis hgℂ hV hW k) Complex.ofReal_injective
    (d := fun k ↦ ((|μ k| ^ t : ℝ) : ℂ))
    (fun k ↦ Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW k)) t).ne')
    (fun r ↦ ((|r| ^ t : ℝ) : ℂ)) (fun _ ↦ rfl) (w := w) (α := α) (by rw [hN_apply]; exact hw)
  simpa [alignmentPower] using hdiag

/-- Vector preservation: any `v ∈ V ∩ W` is fixed by `alignmentPower t` for all `t : ℝ`. -/
theorem alignmentPower_apply_eq_self {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {v : E} (hvV : v ∈ V) (hvW : v ∈ W) (t : ℝ) :
    alignmentPower hgℂ hV hW t v = v := by
  have hw : conjugation hV.isMaximalTotallyReal
      (conjugation hW.isRealSlice.isMaximalTotallyReal v) = ((1 : ℝ) : ℂ) • v := by
    rw [conjugation_apply_of_mem hW.isRealSlice.isMaximalTotallyReal hvW,
      conjugation_apply_of_mem hV.isMaximalTotallyReal hvV, Complex.ofReal_one, one_smul]
  rw [alignmentPower_apply_of_conj_eigen hgℂ hV hW hw t]; simp

/-- Endomorphism preservation: if `X : E →ₗ[ℂ] E` preserves both `V` and `W`, then
`alignmentPower t` commutes with `X` (`(alignmentPower t).conj X = X`). -/
theorem alignmentPower_conj_endomorphism {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V W : Submodule ℝ E} (hV : gℂ.IsRealSlice V) (hW : gℂ.IsCompactRealSlice W)
    {X : Module.End ℂ E} (hXV : ∀ v ∈ V, X v ∈ V) (hXW : ∀ w ∈ W, X w ∈ W) (t : ℝ) :
    (alignmentPower hgℂ hV hW t).conj X = X := by
  let b := alignmentBasis hgℂ hV hW
  let μ := alignmentEigenval hgℂ hV hW
  let σ := conjugation hV.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  have hXσ : conjEnd hV.isMaximalTotallyReal X = X :=
    (mapsTo_iff_conjEnd_eq_self hV.isMaximalTotallyReal).mp hXV
  have hXτ : conjEnd hW.isRealSlice.isMaximalTotallyReal X = X :=
    (mapsTo_iff_conjEnd_eq_self hW.isRealSlice.isMaximalTotallyReal).mp hXW
  ext z
  rw [LinearEquiv.conj_apply]
  have hbasis : ∀ i, alignmentPower hgℂ hV hW t (X ((alignmentPower hgℂ hV hW t).symm (b i))) =
      X (b i) := fun i ↦ by
    have heig : σ (τ (X (b i))) = (μ i : ℂ) • X (b i) := by
      have h1 := LinearMap.congr_fun hXτ (b i)
      have h2 := LinearMap.congr_fun hXσ (τ (b i))
      rw [conjEnd_apply] at h1 h2
      have hcomm : σ (τ (X (b i))) = X (σ (τ (b i))) := by
        calc σ (τ (X (b i))) = σ (X (τ (b i))) := by
              rw [← h1, conjugation_conjugation hW.isRealSlice.isMaximalTotallyReal]
          _ = X (σ (τ (b i))) := by
              rw [← h2, conjugation_conjugation hV.isMaximalTotallyReal]
      rw [hcomm, apply_alignmentBasis hgℂ hV hW i, map_smul]
    rw [alignmentPower_symm, alignmentPower_apply_basis, map_smul, map_smul,
      alignmentPower_apply_of_conj_eigen hgℂ hV hW heig t, smul_smul]
    have hmul : (((|μ i| ^ (-t) : ℝ) : ℂ) * ((|μ i| ^ t : ℝ) : ℂ)) = 1 := by
      norm_cast
      rw [← Real.rpow_add (abs_pos.mpr (alignmentEigenval_ne_zero hgℂ hV hW i)),
        neg_add_cancel, Real.rpow_zero]
    rw [hmul, one_smul]
  rw [← b.sum_repr z]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum, map_smul, hbasis]

/-- **Abelian triple alignment**: any two compatible real slices `(V₁, V₂)` can be mapped by a
simultaneous `ℂ`-linear `gℂ`-isometry into a compatible real-slice triple `(φ(V₁), φ(V₂), W)`. -/
theorem exists_isCompatibleRealSliceTriple_map {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {V₁ V₂ W : Submodule ℝ E} (hV₁ : gℂ.IsRealSlice V₁) (hV₂ : gℂ.IsRealSlice V₂)
    (hW : gℂ.IsCompactRealSlice W) (hcomp : Submodule.AreCompatibleRealForms V₁ V₂) :
    ∃ φ : gℂ.isometryGroup,
      gℂ.IsCompatibleRealSliceTriple
        (V₁.map ((φ.1 : E →ₗ[ℂ] E).restrictScalars ℝ))
        (V₂.map ((φ.1 : E →ₗ[ℂ] E).restrictScalars ℝ)) W := by
  let σ₁ := conjugation hV₁.isMaximalTotallyReal
  let τ := conjugation hW.isRealSlice.isMaximalTotallyReal
  let P₁ := alignmentPower hgℂ hV₁ hW (-1 / 2 : ℝ)
  let V₁' := V₁.map ((P₁ : E →ₗ[ℂ] E).restrictScalars ℝ)
  let V₂' := V₂.map ((P₁ : E →ₗ[ℂ] E).restrictScalars ℝ)
  have hV₁' : gℂ.IsRealSlice V₁' :=
    hV₁.map_linearEquiv P₁ fun z w ↦ apply_alignmentPower_apply hgℂ hV₁ hW (-1 / 2 : ℝ) z w
  have hV₂' : gℂ.IsRealSlice V₂' :=
    hV₂.map_linearEquiv P₁ fun z w ↦ apply_alignmentPower_apply hgℂ hV₁ hW (-1 / 2 : ℝ) z w
  have hcomp₁W : Submodule.AreCompatibleRealForms V₁' W :=
    (alignmentPower_neg_half_isRealSlice_and_compatible hgℂ hV₁ hW).2
  have hconj₁' : ∀ z, conjugation hV₁'.isMaximalTotallyReal z = P₁ (σ₁ (P₁.symm z)) := fun z ↦
    LinearMap.congr_fun (conjugation_map_linearEquiv hV₁.isMaximalTotallyReal P₁) z
  have hcomp₁₂' : Submodule.AreCompatibleRealForms V₁' V₂' := by
    rw [hV₁'.isMaximalTotallyReal.areCompatibleRealForms_iff_mapsTo hV₂'.isMaximalTotallyReal]
    rintro _ ⟨x, hx, rfl⟩
    change conjugation hV₁'.isMaximalTotallyReal (P₁ x) ∈ V₂'
    rw [hconj₁', P₁.symm_apply_apply]
    refine ⟨σ₁ x, ?_, rfl⟩
    exact ((hV₁.isMaximalTotallyReal.areCompatibleRealForms_iff_mapsTo
      hV₂.isMaximalTotallyReal).mp hcomp) x hx
  let P₂ := alignmentPower hgℂ hV₂' hW (-1 / 2 : ℝ)
  let V₁'' := V₁'.map ((P₂ : E →ₗ[ℂ] E).restrictScalars ℝ)
  let V₂'' := V₂'.map ((P₂ : E →ₗ[ℂ] E).restrictScalars ℝ)
  have hV₁'' : gℂ.IsRealSlice V₁'' :=
    hV₁'.map_linearEquiv P₂ fun z w ↦ apply_alignmentPower_apply hgℂ hV₂' hW (-1 / 2 : ℝ) z w
  have hV₂'' : gℂ.IsRealSlice V₂'' :=
    hV₂'.map_linearEquiv P₂ fun z w ↦ apply_alignmentPower_apply hgℂ hV₂' hW (-1 / 2 : ℝ) z w
  have hcomp₂W : Submodule.AreCompatibleRealForms V₂'' W :=
    (alignmentPower_neg_half_isRealSlice_and_compatible hgℂ hV₂' hW).2
  have hcomm_σ₁'_N₂ : ∀ z,
      conjugation hV₂'.isMaximalTotallyReal (τ (conjugation hV₁'.isMaximalTotallyReal z)) =
      conjugation hV₁'.isMaximalTotallyReal
        (conjugation hV₂'.isMaximalTotallyReal (τ z)) := fun z ↦ by
    have h12' := LinearMap.congr_fun ((hV₁'.isMaximalTotallyReal.areCompatibleRealForms_iff
      hV₂'.isMaximalTotallyReal).mp hcomp₁₂') (τ z)
    have h1W := LinearMap.congr_fun ((hV₁'.isMaximalTotallyReal.areCompatibleRealForms_iff
      hW.isRealSlice.isMaximalTotallyReal).mp hcomp₁W) z
    simp only [LinearMap.comp_apply] at h12' h1W
    change conjugation hV₂'.isMaximalTotallyReal
        (conjugation hW.isRealSlice.isMaximalTotallyReal
          (conjugation hV₁'.isMaximalTotallyReal z)) =
      conjugation hV₁'.isMaximalTotallyReal
        (conjugation hV₂'.isMaximalTotallyReal
          (conjugation hW.isRealSlice.isMaximalTotallyReal z))
    rw [← h1W, h12']
  have hP₂_comm_σ₁' : ∀ z,
      P₂ (conjugation hV₁'.isMaximalTotallyReal z) =
        conjugation hV₁'.isMaximalTotallyReal (P₂ z) := by
    let b₂ := alignmentBasis hgℂ hV₂' hW
    let μ₂ := alignmentEigenval hgℂ hV₂' hW
    have hbasis : ∀ i, P₂ (conjugation hV₁'.isMaximalTotallyReal (b₂ i)) =
        conjugation hV₁'.isMaximalTotallyReal (P₂ (b₂ i)) := fun i ↦ by
      have heig : conjugation hV₂'.isMaximalTotallyReal
          (τ (conjugation hV₁'.isMaximalTotallyReal (b₂ i))) =
          (μ₂ i : ℂ) • conjugation hV₁'.isMaximalTotallyReal (b₂ i) := by
        rw [hcomm_σ₁'_N₂]
        have hbi := apply_alignmentBasis hgℂ hV₂' hW i
        change conjugation hV₁'.isMaximalTotallyReal
          (conjugation hV₂'.isMaximalTotallyReal (τ (b₂ i))) = _
        rw [hbi, map_smulₛₗ, Complex.conj_ofReal]
      change alignmentPower hgℂ hV₂' hW (-1 / 2 : ℝ)
          (conjugation hV₁'.isMaximalTotallyReal (b₂ i)) =
        conjugation hV₁'.isMaximalTotallyReal
          (alignmentPower hgℂ hV₂' hW (-1 / 2 : ℝ) (b₂ i))
      rw [alignmentPower_apply_of_conj_eigen hgℂ hV₂' hW heig (-1 / 2 : ℝ),
        alignmentPower_apply_basis, map_smulₛₗ, Complex.conj_ofReal]
    intro z
    rw [← b₂.sum_repr z]
    simp only [map_sum, map_smul, map_smulₛₗ, hbasis]
  have hV₁''_eq : V₁'' = V₁' := by
    ext z
    rw [← conjugation_eq_self_iff hV₁'.isMaximalTotallyReal]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change conjugation hV₁'.isMaximalTotallyReal (P₂ w) = P₂ w
      rw [← hP₂_comm_σ₁', conjugation_apply_of_mem hV₁'.isMaximalTotallyReal hw]
    · intro hz
      refine ⟨P₂.symm z, ?_, P₂.apply_symm_apply z⟩
      change P₂.symm z ∈ V₁'
      rw [← conjugation_eq_self_iff hV₁'.isMaximalTotallyReal]
      have hsymm : P₂.symm (conjugation hV₁'.isMaximalTotallyReal z) =
          conjugation hV₁'.isMaximalTotallyReal (P₂.symm z) := by
        apply P₂.injective
        rw [P₂.apply_symm_apply, hP₂_comm_σ₁', P₂.apply_symm_apply]
      rw [← hsymm, hz]
  have hcomp₁₂'' : Submodule.AreCompatibleRealForms V₁'' V₂'' := by
    rw [hV₁''.isMaximalTotallyReal.areCompatibleRealForms_iff_mapsTo hV₂''.isMaximalTotallyReal]
    rintro _ ⟨x, hx, rfl⟩
    have hconj₁'' : ∀ z, conjugation hV₁''.isMaximalTotallyReal z =
        P₂ (conjugation hV₁'.isMaximalTotallyReal (P₂.symm z)) := fun z ↦
      LinearMap.congr_fun (conjugation_map_linearEquiv hV₁'.isMaximalTotallyReal P₂) z
    change conjugation hV₁''.isMaximalTotallyReal (P₂ x) ∈ V₂''
    rw [hconj₁'', P₂.symm_apply_apply]
    exact ⟨conjugation hV₁'.isMaximalTotallyReal x,
      ((hV₁'.isMaximalTotallyReal.areCompatibleRealForms_iff_mapsTo
        hV₂'.isMaximalTotallyReal).mp hcomp₁₂') x hx, rfl⟩
  have hcomp₁W'' : Submodule.AreCompatibleRealForms V₁'' W := hV₁''_eq ▸ hcomp₁W
  let P₁_mem : gℂ.isometryGroup :=
    ⟨P₁, alignmentPower_mem_isometryGroup hgℂ hV₁ hW (-1 / 2 : ℝ)⟩
  let P₂_mem : gℂ.isometryGroup :=
    ⟨P₂, alignmentPower_mem_isometryGroup hgℂ hV₂' hW (-1 / 2 : ℝ)⟩
  refine ⟨P₂_mem * P₁_mem, ?_⟩
  have hmul_apply : ∀ x, ((P₂_mem * P₁_mem : gℂ.isometryGroup).1 : E →ₗ[ℂ] E) x = P₂ (P₁ x) :=
    fun _ ↦ rfl
  have hmap : ∀ U : Submodule ℝ E,
      U.map (((P₂_mem * P₁_mem : gℂ.isometryGroup).1 : E →ₗ[ℂ] E).restrictScalars ℝ) =
        (U.map ((P₁ : E →ₗ[ℂ] E).restrictScalars ℝ)).map ((P₂ : E →ₗ[ℂ] E).restrictScalars ℝ) := by
    intro U; ext z
    simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, hmul_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨P₁ x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [hmap V₁, hmap V₂, isCompatibleRealSliceTriple_iff]
  exact ⟨hV₁'', hV₂'', hW, hcomp₁₂'', hcomp₁W'', hcomp₂W⟩

end SpectralAlignment

section Witnesses

/-- Standard `1+1`-Minkowski form `(x₁, x₂), (y₁, y₂) ↦ x₁ y₁ - x₂ y₂` on `ℝ × ℝ`. -/
def minkowskiTwoForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x.1 * y.1 - x.2 * y.2) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp, grind =]
theorem minkowskiTwoForm_apply (x y : ℝ × ℝ) :
    minkowskiTwoForm x y = x.1 * y.1 - x.2 * y.2 := by rfl

/-- Sheared involution `(x₁, x₂) ↦ (-x₁ + 2 x₂, x₂)` on `ℝ × ℝ`. -/
def shearedInvolution : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (-x.1 + 2 * x.2, x.2)
  map_add' _ _ := Prod.ext (by simp; ring) rfl
  map_smul' _ _ := Prod.ext (by simp; ring) rfl

@[simp, grind =]
theorem shearedInvolution_apply (x : ℝ × ℝ) :
    shearedInvolution x = (-x.1 + 2 * x.2, x.2) := by rfl

/-- `minkowskiTwoForm` is symmetric. -/
theorem isSymm_minkowskiTwoForm : minkowskiTwoForm.IsSymm where
  eq x y := by simp [minkowskiTwoForm]; ring

/-- `minkowskiTwoForm` is nondegenerate. -/
theorem nondegenerate_minkowskiTwoForm : minkowskiTwoForm.Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext (by simpa [minkowskiTwoForm_apply] using hx (1, 0))
      (by simpa [minkowskiTwoForm_apply] using hx (0, 1)),
   fun y hy ↦ Prod.ext (by simpa [minkowskiTwoForm_apply] using hy (1, 0))
      (by simpa [minkowskiTwoForm_apply] using hy (0, 1))⟩

/-- `shearedInvolution` is a linear involution (`shearedInvolution ∘ₗ shearedInvolution = id`). -/
theorem shearedInvolution_comp_self : shearedInvolution ∘ₗ shearedInvolution = LinearMap.id :=
  LinearMap.ext fun x ↦ Prod.ext (by change -(-x.1 + 2 * x.2) + 2 * x.2 = x.1; ring) rfl

/-- Hypothesis-sharpness witness: `shearedInvolution` is an involution on
`(ℝ × ℝ, minkowskiTwoForm)` whose twisted form `minkowskiTwoForm.compRight shearedInvolution`
fails symmetry and hence is not a Cartan involution. -/
theorem not_isCartanInvolution_shearedInvolution :
    ¬ minkowskiTwoForm.IsCartanInvolution shearedInvolution := fun h ↦ by
  have h1 := h.isSymm_compRight.eq (1, 0) (0, 1)
  simp [minkowskiTwoForm_apply, shearedInvolution_apply] at h1

/-- Complex dot product form `∑ i, z i * w i` on `Fin 3 → ℂ`. -/
def lorentzThreeComplexForm : LinearMap.BilinForm ℂ (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun z w ↦ ∑ i : Fin 3, z i * w i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_left_comm, ← Finset.mul_sum])

@[simp, grind =]
theorem lorentzThreeComplexForm_apply (z w : Fin 3 → ℂ) :
    lorentzThreeComplexForm z w = ∑ i : Fin 3, z i * w i := by rfl

/-- Real slice `{v | (v 0).im = 0 ∧ (v 1).im = 0 ∧ (v 2).re = 0}` inside `Fin 3 → ℂ` carrying
signature `(2, 1)`. -/
def lorentzThreeRealSlice : Submodule ℝ (Fin 3 → ℂ) where
  carrier := {v | (v 0).im = 0 ∧ (v 1).im = 0 ∧ (v 2).re = 0}
  add_mem' {u v} hu hv := by simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
  zero_mem' := by simp
  smul_mem' r {v} hv := by simp [Complex.real_smul, hv.1, hv.2.1, hv.2.2]

@[simp, grind =]
theorem mem_lorentzThreeRealSlice_iff {v : Fin 3 → ℂ} :
    v ∈ lorentzThreeRealSlice ↔ (v 0).im = 0 ∧ (v 1).im = 0 ∧ (v 2).re = 0 := Iff.rfl

/-- `lorentzThreeComplexForm` is symmetric. -/
theorem isSymm_lorentzThreeComplexForm : lorentzThreeComplexForm.IsSymm where
  eq z w := by
    simp only [lorentzThreeComplexForm_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `lorentzThreeRealSlice` is a real slice of `lorentzThreeComplexForm`. -/
theorem isRealSlice_lorentzThreeRealSlice :
    lorentzThreeComplexForm.IsRealSlice lorentzThreeRealSlice := by
  have hmax : TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (Fin 3 → ℂ) Complex.I).restrictScalars ℝ) lorentzThreeRealSlice := by
    rw [TauCeti.isMaximalTotallyReal_iff]
    refine ⟨Submodule.disjoint_def.mpr fun v hv₁ ⟨w, hw, hwv⟩ ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun z _ ↦ ?_⟩
    · have hwv_apply : ∀ i, Complex.I * w i = v i := fun i ↦ congrFun hwv i
      ext i; fin_cases i <;> dsimp only
      · exact Complex.ext (by rw [← hwv_apply ⟨0, by decide⟩]; simp [hw.1]) hv₁.1
      · exact Complex.ext (by rw [← hwv_apply ⟨1, by decide⟩]; simp [hw.2.1]) hv₁.2.1
      · exact Complex.ext hv₁.2.2 (by rw [← hwv_apply ⟨2, by decide⟩]; simp [hw.2.2])
    · refine Submodule.mem_sup.mpr
        ⟨![((z 0).re : ℂ), ((z 1).re : ℂ), Complex.I * (z 2).im], by simp [lorentzThreeRealSlice],
          Complex.I • ![((z 0).im : ℂ), ((z 1).im : ℂ), -Complex.I * (z 2).re],
          ⟨![((z 0).im : ℂ), ((z 1).im : ℂ), -Complex.I * (z 2).re],
            by simp [lorentzThreeRealSlice], rfl⟩, ?_⟩
      ext i; fin_cases i <;> apply Complex.ext <;> simp
  refine isRealSlice_iff.mpr ⟨hmax, fun x hx y hy ↦ ?_⟩
  simp only [lorentzThreeComplexForm_apply, Fin.sum_univ_three, Complex.add_im, Complex.mul_im]
  simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

/-- Standard compact real slice `{v | ∀ i, (v i).im = 0}` inside `Fin 3 → ℂ`. -/
def euclideanThreeRealSlice : Submodule ℝ (Fin 3 → ℂ) where
  carrier := {v | ∀ i, (v i).im = 0}
  add_mem' {u v} hu hv i := by simp [hu i, hv i]
  zero_mem' _ := by simp
  smul_mem' r {v} hv i := by simp [Complex.real_smul, hv i]

@[simp, grind =]
theorem mem_euclideanThreeRealSlice_iff {v : Fin 3 → ℂ} :
    v ∈ euclideanThreeRealSlice ↔ ∀ i, (v i).im = 0 := Iff.rfl

/-- `euclideanThreeRealSlice` is a compact real slice of `lorentzThreeComplexForm`. -/
theorem isCompactRealSlice_euclideanThreeRealSlice :
    lorentzThreeComplexForm.IsCompactRealSlice euclideanThreeRealSlice := by
  have hmax : TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (Fin 3 → ℂ) Complex.I).restrictScalars ℝ) euclideanThreeRealSlice := by
    rw [TauCeti.isMaximalTotallyReal_iff]
    refine ⟨Submodule.disjoint_def.mpr fun v hv₁ ⟨w, hw, hwv⟩ ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun z _ ↦ ?_⟩
    · ext i; exact Complex.ext (by rw [← congrFun hwv i]; simp [hw i]) (hv₁ i)
    · refine Submodule.mem_sup.mpr
        ⟨fun i ↦ ((z i).re : ℂ), fun _ ↦ by simp,
          Complex.I • fun i ↦ ((z i).im : ℂ),
          ⟨fun i ↦ ((z i).im : ℂ), fun _ ↦ by simp, rfl⟩, ?_⟩
      ext i; apply Complex.ext <;> simp
  have hrs : lorentzThreeComplexForm.IsRealSlice euclideanThreeRealSlice :=
    isRealSlice_iff.mpr ⟨hmax, fun x hx y hy ↦ by
      simp [lorentzThreeComplexForm_apply, Fin.sum_univ_three, hx 0, hx 1, hx 2, hy 0, hy 1, hy 2]⟩
  refine isCompactRealSlice_iff.mpr ⟨hrs, fun x hx0 ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, (x.1 i).re ≠ 0 := by
    by_contra! h; exact hx0 (Subtype.ext (funext fun i ↦ Complex.ext (h i) (x.2 i)))
  rw [LinearMap.BilinMap.toQuadraticMap_apply, realSliceForm_apply]
  have hsum : (lorentzThreeComplexForm x.1 x.1).re = ∑ i : Fin 3, (x.1 i).re ^ 2 := by
    simp [lorentzThreeComplexForm_apply, Fin.sum_univ_three, x.2 0, x.2 1, x.2 2, sq]
  rw [hsum]
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

end Witnesses

end LinearMap.BilinForm
