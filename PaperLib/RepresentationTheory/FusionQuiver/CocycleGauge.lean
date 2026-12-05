module

public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import PaperLib.Algebra.HopfAlgebra.CocycleComodule
public import PaperLib.Algebra.HopfAlgebra.TwoCocycleHopf

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Hopf $2$-Cocycle Cohomology and Slice Calculus

Over commutative semirings and rings, this module develops convolution-slice operators
(`HopfAlgebra.lSlice`, `HopfAlgebra.rSlice`), normalized convolution-invertible $1$-cochains
(`HopfAlgebra.NormalizedOneCochain`), cohomologous Hopf $2$-cocycles
(`HopfAlgebra.TwoCocycle.Cohomologous`), and the gauge bialgebra isomorphism
`HopfAlgebra.TwoCocycle.gaugeBialgEquiv` under standard Lean axioms.

## Main declarations

- `HopfAlgebra.lSlice`, `HopfAlgebra.rSlice`, `HopfAlgebra.sum_coassoc`,
  `HopfAlgebra.sum_coassoc₄`.
- `HopfAlgebra.NormalizedOneCochain`, `HopfAlgebra.NormalizedOneCochain.mulCoalgHom`,
  `HopfAlgebra.TwoCocycle.CohomologousVia`, `HopfAlgebra.TwoCocycle.Cohomologous`,
  `HopfAlgebra.TwoCocycle.gaugeMap`, `HopfAlgebra.TwoCocycle.gaugeCoalgHom`,
  `HopfAlgebra.TwoCocycle.gaugeBialgEquiv`.
-/

@[expose] public section
open scoped Coalgebra TensorProduct
open Coalgebra WithConv

namespace HopfAlgebra

section SliceCalculus
variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Left convolution-slice operator $x \mapsto \sum f(x_{(1)})\,x_{(2)}$. -/
noncomputable def lSlice (f : C →ₗ[R] R) : C →ₗ[R] C :=
  (TensorProduct.lid R C).toLinearMap ∘ₗ f.rTensor C ∘ₗ Coalgebra.comul

theorem lSlice_def (f : C →ₗ[R] R) :
    lSlice f = (TensorProduct.lid R C).toLinearMap ∘ₗ f.rTensor C ∘ₗ Coalgebra.comul := rfl

/-- Right convolution-slice operator $x \mapsto \sum x_{(1)}\,f(x_{(2)})$. -/
noncomputable def rSlice (f : C →ₗ[R] R) : C →ₗ[R] C :=
  (TensorProduct.rid R C).toLinearMap ∘ₗ f.lTensor C ∘ₗ Coalgebra.comul

theorem rSlice_def (f : C →ₗ[R] R) :
    rSlice f = (TensorProduct.rid R C).toLinearMap ∘ₗ f.lTensor C ∘ₗ Coalgebra.comul := rfl

theorem lSlice_repr {ι : Type*} (f : C →ₗ[R] R) {c : C} (rc : Coalgebra.Repr R c ι) :
    lSlice f c = ∑ i ∈ rc.index, f (rc.left i) • rc.right i := by
  simp [lSlice, ← rc.eq, map_sum]

theorem rSlice_repr {ι : Type*} (f : C →ₗ[R] R) {c : C} (rc : Coalgebra.Repr R c ι) :
    rSlice f c = ∑ i ∈ rc.index, f (rc.right i) • rc.left i := by
  simp [rSlice, ← rc.eq, map_sum]

@[simp] theorem lSlice_counit : lSlice (Coalgebra.counit (R := R) (A := C)) = LinearMap.id :=
  LinearMap.ext fun c ↦ by simp [lSlice]

@[simp] theorem rSlice_counit : rSlice (Coalgebra.counit (R := R) (A := C)) = LinearMap.id :=
  LinearMap.ext fun c ↦ by simp [rSlice]

theorem ofConv_eq_counit {A : Type*} [Semiring A] [Algebra R A]
    {f : WithConv (C →ₗ[R] A)} (h : f = 1) :
    f.ofConv = Algebra.linearMap R A ∘ₗ Coalgebra.counit := by
  ext c; simpa using congrArg (fun u : WithConv (C →ₗ[R] A) ↦ u.ofConv c) h

theorem lSlice_comp (f g : C →ₗ[R] R) :
    lSlice f ∘ₗ lSlice g = lSlice (WithConv.toConv g * WithConv.toConv f).ofConv :=
  LinearMap.ext fun c ↦ by
    simpa [lSlice] using Coalgebra.LeftComodule.lid_rTensor_lcoact_comp
      (WithConv.toConv f) (WithConv.toConv g) c

theorem sum_coassoc {M : Type*} [AddCommMonoid M] [Module R M]
    (T : C ⊗[R] (C ⊗[R] C) →ₗ[R] M) (c : C) :
    ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
      T (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
        (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] (ℛ R c).right i)) =
    ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).right i)).index,
      T (((ℛ R c).left i) ⊗ₜ[R]
        (((ℛ R ((ℛ R c).right i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right j))) := by
  simpa [map_sum] using congrArg T (Coalgebra.sum_tmul_tmul_eq (ℛ R c)
    (fun i ↦ ℛ R ((ℛ R c).left i)) (fun i ↦ ℛ R ((ℛ R c).right i)))

theorem sum_coassoc₄ {M : Type*} [AddCommMonoid M] [Module R M]
    (T : (C ⊗[R] C) ⊗[R] (C ⊗[R] C) →ₗ[R] M) (c : C) :
    ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
      ∑ k ∈ (ℛ R ((ℛ R c).right i)).index,
        T ((((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).left i)).right j)) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).right i)).left k) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right k))) =
    ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).right i)).index,
      ∑ k ∈ (ℛ R ((ℛ R ((ℛ R c).right i)).left j)).index,
        T ((((ℛ R c).left i) ⊗ₜ[R] ((ℛ R ((ℛ R ((ℛ R c).right i)).left j)).left k)) ⊗ₜ[R]
          (((ℛ R ((ℛ R ((ℛ R c).right i)).left j)).right k) ⊗ₜ[R]
            ((ℛ R ((ℛ R c).right i)).right j))) := by
  let G : C ⊗[R] (C ⊗[R] C) →ₗ[R] M := T ∘ₗ
    (TensorProduct.assoc R C C (C ⊗[R] C)).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul)
  have h1 := sum_coassoc G c
  simp only [G, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] at h1
  have hL : ∀ i ∈ (ℛ R c).index, ∀ j ∈ (ℛ R ((ℛ R c).left i)).index,
      T ((TensorProduct.assoc R C C (C ⊗[R] C)).symm
        (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] Coalgebra.comul ((ℛ R c).right i)))) =
      ∑ k ∈ (ℛ R ((ℛ R c).right i)).index,
        T ((((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).left i)).right j)) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).right i)).left k) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right k))) :=
    fun i _ j _ ↦ by
      simp [← (ℛ R ((ℛ R c).right i)).eq, TensorProduct.tmul_sum, map_sum]
  refine (Finset.sum_congr rfl fun i hi ↦
    Finset.sum_congr rfl fun j hj ↦ (hL i hi j hj).symm).trans
    (h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  let H : C ⊗[R] (C ⊗[R] C) →ₗ[R] M := T ∘ₗ
    (TensorProduct.assoc R C C (C ⊗[R] C)).symm.toLinearMap ∘ₗ
    TensorProduct.mk R C (C ⊗[R] (C ⊗[R] C)) ((ℛ R c).left i)
  have h2 := (sum_coassoc H ((ℛ R c).right i)).symm
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h2
  simp [H, ← (ℛ R ((ℛ R ((ℛ R c).right i)).right j)).eq, TensorProduct.tmul_sum, map_sum]

theorem rSlice_comp (f g : C →ₗ[R] R) :
    rSlice f ∘ₗ rSlice g = rSlice (WithConv.toConv f * WithConv.toConv g).ofConv :=
  LinearMap.ext fun c ↦ by
    let T : C ⊗[R] (C ⊗[R] C) →ₗ[R] C := (TensorProduct.rid R C).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.mul' R R ∘ₗ TensorProduct.map f g)
    have h1 : (rSlice f ∘ₗ rSlice g) c =
        ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
          T (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
            (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] (ℛ R c).right i)) := by
      change rSlice f (rSlice g c) = _
      rw [rSlice_repr g (ℛ R c), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_smul, rSlice_repr f (ℛ R _), Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, smul_smul, mul_comm]
    rw [h1, sum_coassoc, rSlice_repr _ (ℛ R c)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(ℛ R ((ℛ R c).right i)).convMul_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T]

theorem lSlice_rSlice_comm (f g : C →ₗ[R] R) :
    lSlice f ∘ₗ rSlice g = rSlice g ∘ₗ lSlice f := LinearMap.ext fun c ↦ by
  let T : C ⊗[R] (C ⊗[R] C) →ₗ[R] C := (TensorProduct.lid R C).toLinearMap ∘ₗ
    TensorProduct.map f ((TensorProduct.rid R C).toLinearMap ∘ₗ g.lTensor C)
  have hT' (a x b : C) : T (a ⊗ₜ[R] (x ⊗ₜ[R] b)) = (f a * g b) • x := by
    simp [T, smul_smul, mul_comm]
  have hL : (lSlice f ∘ₗ rSlice g) c =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
        T (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] (ℛ R c).right i)) := by
    change lSlice f (rSlice g c) = _
    rw [rSlice_repr g (ℛ R c), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, lSlice_repr f (ℛ R _), Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hT', smul_smul, mul_comm]
  have hR : (rSlice g ∘ₗ lSlice f) c =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).right i)).index,
        T (((ℛ R c).left i) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).right i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right j))) := by
    change rSlice g (lSlice f c) = _
    rw [lSlice_repr f (ℛ R c), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, rSlice_repr g (ℛ R _), Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hT', smul_smul]
  exact hL.trans ((sum_coassoc T c).trans hR.symm)

theorem comul_lSlice (f : C →ₗ[R] R) (c : C) :
    Coalgebra.comul (lSlice f c) =
      TensorProduct.map (lSlice f) LinearMap.id (Coalgebra.comul c) := by
  let T : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] C :=
    (TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ f.rTensor (C ⊗[R] C)
  have hL : Coalgebra.comul (lSlice f c) =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).right i)).index,
        T (((ℛ R c).left i) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).right i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right j))) := by
    rw [lSlice_repr f (ℛ R c), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, ← (ℛ R _).eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, TensorProduct.smul_tmul']
  have hR : TensorProduct.map (lSlice f) LinearMap.id (Coalgebra.comul c) =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
        T (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] (ℛ R c).right i)) := by
    rw [← (ℛ R c).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [TensorProduct.map_tmul, lSlice_repr f (ℛ R _), TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, TensorProduct.smul_tmul']
  exact hL.trans ((sum_coassoc T c).symm.trans hR.symm)

theorem comul_rSlice (f : C →ₗ[R] R) (c : C) :
    Coalgebra.comul (rSlice f c) =
      TensorProduct.map LinearMap.id (rSlice f) (Coalgebra.comul c) := by
  let T : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] C := TensorProduct.map LinearMap.id
    ((TensorProduct.rid R C).toLinearMap ∘ₗ f.lTensor C)
  have hL : Coalgebra.comul (rSlice f c) =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
        T (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] (ℛ R c).right i)) := by
    rw [rSlice_repr f (ℛ R c), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, ← (ℛ R _).eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, TensorProduct.smul_tmul']
  have hR : TensorProduct.map LinearMap.id (rSlice f) (Coalgebra.comul c) =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).right i)).index,
        T (((ℛ R c).left i) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).right i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right j))) := by
    rw [← (ℛ R c).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [TensorProduct.map_tmul, rSlice_repr f (ℛ R _), TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, TensorProduct.tmul_smul]
  exact hL.trans ((sum_coassoc T c).trans hR.symm)

theorem rSlice_left_eq_lSlice_right (f : C →ₗ[R] R) (c : C) :
    TensorProduct.map (rSlice f) LinearMap.id (Coalgebra.comul c) =
      TensorProduct.map LinearMap.id (lSlice f) (Coalgebra.comul c) := by
  let T : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] C := TensorProduct.map LinearMap.id
    ((TensorProduct.lid R C).toLinearMap ∘ₗ f.rTensor C)
  have hL : TensorProduct.map (rSlice f) LinearMap.id (Coalgebra.comul c) =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).left i)).index,
        T (((ℛ R ((ℛ R c).left i)).left j) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).left i)).right j) ⊗ₜ[R] (ℛ R c).right i)) := by
    rw [← (ℛ R c).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [TensorProduct.map_tmul, rSlice_repr f (ℛ R _), TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, TensorProduct.smul_tmul']
  have hR : TensorProduct.map LinearMap.id (lSlice f) (Coalgebra.comul c) =
      ∑ i ∈ (ℛ R c).index, ∑ j ∈ (ℛ R ((ℛ R c).right i)).index,
        T (((ℛ R c).left i) ⊗ₜ[R]
          (((ℛ R ((ℛ R c).right i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R c).right i)).right j))) := by
    rw [← (ℛ R c).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [TensorProduct.map_tmul, lSlice_repr f (ℛ R _), TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, TensorProduct.tmul_smul]
  exact hL.trans ((sum_coassoc T c).trans hR.symm)

theorem lSlice_coalgHom (φ : D →ₗc[R] C) (f : C →ₗ[R] R) :
    lSlice f ∘ₗ φ.toLinearMap = φ.toLinearMap ∘ₗ lSlice (f ∘ₗ φ.toLinearMap) :=
  LinearMap.ext fun d ↦ by
    simp only [lSlice, LinearMap.comp_apply]
    have hcom := LinearMap.congr_fun φ.map_comp_comul d
    simp only [LinearMap.comp_apply] at hcom
    rw [← hcom, ← (ℛ R d).eq]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul]

theorem rSlice_coalgHom (φ : D →ₗc[R] C) (f : C →ₗ[R] R) :
    rSlice f ∘ₗ φ.toLinearMap = φ.toLinearMap ∘ₗ rSlice (f ∘ₗ φ.toLinearMap) :=
  LinearMap.ext fun d ↦ by
    simp only [rSlice, LinearMap.comp_apply]
    have hcom := LinearMap.congr_fun φ.map_comp_comul d
    simp only [LinearMap.comp_apply] at hcom
    rw [← hcom, ← (ℛ R d).eq]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul]
end SliceCalculus

/-- A normalized convolution-invertible $1$-cochain $\gamma \colon K \to_R R$ on an $R$-bialgebra
$K$, carrying its explicit convolution inverse $\gamma^{-1}$ and satisfying $\gamma(1_K) = 1_R$. -/
@[ext] structure NormalizedOneCochain (R K : Type*) [CommSemiring R] [Semiring K]
    [Bialgebra R K] where
  /-- Underlying $R$-linear functional $\gamma \colon K \to_R R$. -/
  toLinearMap : K →ₗ[R] R
  /-- Convolution inverse $\gamma^{-1} \colon K \to_R R$. -/
  inv : K →ₗ[R] R
  /-- Right convolution inverse law $\gamma * \gamma^{-1} = \varepsilon$. -/
  convMul_inv : WithConv.toConv toLinearMap * WithConv.toConv inv = 1
  /-- Left convolution inverse law $\gamma^{-1} * \gamma = \varepsilon$. -/
  inv_convMul : WithConv.toConv inv * WithConv.toConv toLinearMap = 1
  /-- Unit normalization $\gamma(1_K) = 1_R$. -/
  map_one : toLinearMap 1 = 1

namespace NormalizedOneCochain
variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

instance : FunLike (NormalizedOneCochain R K) K R where
  coe γ := γ.toLinearMap
  coe_injective γ₁ γ₂ h := by
    have hlin : γ₁.toLinearMap = γ₂.toLinearMap := LinearMap.ext (congr_fun h)
    have hinv : γ₁.inv = γ₂.inv := WithConv.toConv_injective <|
      left_inv_eq_right_inv (hlin ▸ γ₁.inv_convMul) γ₂.convMul_inv
    cases γ₁; cases γ₂; simp only at hlin hinv; subst hlin; subst hinv; rfl

@[simp, grind =] theorem coe_toLinearMap (γ : NormalizedOneCochain R K) : ⇑γ.toLinearMap = γ := rfl

@[simp, grind =] theorem toLinearMap_apply (γ : NormalizedOneCochain R K) (x : K) :
    γ.toLinearMap x = γ x := rfl

@[simp, grind =] theorem apply_one (γ : NormalizedOneCochain R K) : γ 1 = 1 := γ.map_one

@[simp, grind =] theorem inv_one (γ : NormalizedOneCochain R K) : γ.inv 1 = 1 := by
  let h1 : Coalgebra.Repr R (1 : K) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  have h := LinearMap.congr_fun (ofConv_eq_counit γ.convMul_inv) (1 : K)
  rw [h1.convMul_apply] at h
  simpa [h1, γ.map_one, Bialgebra.counit_one] using h

variable (R K) in
/-- Trivial normalized $1$-cochain given by the counit $\varepsilon_K$. -/
def trivial : NormalizedOneCochain R K :=
  ⟨Coalgebra.counit, Coalgebra.counit, mul_one 1, mul_one 1, Bialgebra.counit_one⟩

@[simp, grind =] theorem trivial_toLinearMap :
    (trivial R K).toLinearMap = Coalgebra.counit := rfl

@[simp, grind =] theorem trivial_inv : (trivial R K).inv = Coalgebra.counit := rfl

@[simp, grind =] theorem trivial_apply (x : K) : trivial R K x = Coalgebra.counit x := rfl

instance : Inhabited (NormalizedOneCochain R K) := ⟨trivial R K⟩

/-- Inversion $\gamma \mapsto \gamma^{-1}$ of normalized $1$-cochains. -/
def symm (γ : NormalizedOneCochain R K) : NormalizedOneCochain R K :=
  ⟨γ.inv, γ.toLinearMap, γ.inv_convMul, γ.convMul_inv, γ.inv_one⟩

@[simp, grind =] theorem symm_toLinearMap (γ : NormalizedOneCochain R K) :
    γ.symm.toLinearMap = γ.inv := rfl

@[simp, grind =] theorem symm_inv (γ : NormalizedOneCochain R K) :
    γ.symm.inv = γ.toLinearMap := rfl

@[simp, grind =] theorem symm_apply (γ : NormalizedOneCochain R K) (x : K) :
    γ.symm x = γ.inv x := rfl

@[simp] theorem symm_symm (γ : NormalizedOneCochain R K) : γ.symm.symm = γ := rfl

/-- Convolution product $\gamma_1 * \gamma_2$ of normalized $1$-cochains. -/
noncomputable def convMul (γ₁ γ₂ : NormalizedOneCochain R K) : NormalizedOneCochain R K where
  toLinearMap := (WithConv.toConv γ₁.toLinearMap * WithConv.toConv γ₂.toLinearMap).ofConv
  inv := (WithConv.toConv γ₂.inv * WithConv.toConv γ₁.inv).ofConv
  convMul_inv := by
    change (WithConv.toConv γ₁.toLinearMap * WithConv.toConv γ₂.toLinearMap) *
      (WithConv.toConv γ₂.inv * WithConv.toConv γ₁.inv) = 1
    rw [mul_assoc, ← mul_assoc (WithConv.toConv γ₂.toLinearMap), γ₂.convMul_inv, one_mul,
      γ₁.convMul_inv]
  inv_convMul := by
    change (WithConv.toConv γ₂.inv * WithConv.toConv γ₁.inv) *
      (WithConv.toConv γ₁.toLinearMap * WithConv.toConv γ₂.toLinearMap) = 1
    rw [mul_assoc, ← mul_assoc (WithConv.toConv γ₁.inv), γ₁.inv_convMul, one_mul, γ₂.inv_convMul]
  map_one := by
    let h1 : Coalgebra.Repr R (1 : K) Unit :=
      ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
    change (WithConv.toConv γ₁.toLinearMap * WithConv.toConv γ₂.toLinearMap).ofConv 1 = 1
    rw [h1.convMul_apply]
    simp [h1, γ₁.map_one, γ₂.map_one]

/-- Tensor-square functional $x \otimes y \mapsto \gamma(x)\,\gamma(y)$ on $K \otimes_R K$. -/
noncomputable def tensorPair (f : K →ₗ[R] R) : K ⊗[R] K →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map f f

theorem tensorPair_def (f : K →ₗ[R] R) :
    tensorPair f = LinearMap.mul' R R ∘ₗ TensorProduct.map f f := rfl

@[simp, grind =] theorem tensorPair_tmul (f : K →ₗ[R] R) (x y : K) :
    tensorPair f (x ⊗ₜ[R] y) = f x * f y := rfl

theorem toConv_tensorPair_mul (f g : K →ₗ[R] R) :
    WithConv.toConv (tensorPair f) * WithConv.toConv (tensorPair g) =
      WithConv.toConv (tensorPair (WithConv.toConv f * WithConv.toConv g).ofConv) := by
  apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
  rw [((ℛ R x).tmul (ℛ R y)).convMul_apply, tensorPair_tmul, (ℛ R x).convMul_apply,
    (ℛ R y).convMul_apply, Finset.sum_mul]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, tensorPair_tmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    change _ = f _ * g _ * (f _ * g _); ring

/-- Multiplication on $K$ bundled as a coalgebra homomorphism $K \otimes_R K \to_R K$. -/
noncomputable def mulCoalgHom : K ⊗[R] K →ₗc[R] K where
  toLinearMap := LinearMap.mul' R K
  counit_comp := TensorProduct.ext' fun x y ↦ by
    simp [TensorProduct.counit_tmul, Bialgebra.counit_mul, mul_comm]
  map_comp_comul := TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.mul'_apply, Bialgebra.comul_mul]
    rw [← ((ℛ R x).tmul (ℛ R y)).eq, map_sum, ← (ℛ R x).eq, ← (ℛ R y).eq, Finset.sum_mul]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Algebra.TensorProduct.tmul_mul_tmul ..).symm

@[grind =] theorem mulCoalgHom_toLinearMap :
    (mulCoalgHom (R := R) (K := K)).toLinearMap = LinearMap.mul' R K := rfl

@[simp, grind =] theorem mulCoalgHom_apply (z : K ⊗[R] K) :
    mulCoalgHom z = LinearMap.mul' R K z := rfl

@[simp, grind =] theorem mulCoalgHom_tmul (x y : K) :
    mulCoalgHom (x ⊗ₜ[R] y) = x * y := rfl

theorem toConv_comp_mul_mul (f g : K →ₗ[R] R) :
    WithConv.toConv (f ∘ₗ LinearMap.mul' R K) * WithConv.toConv (g ∘ₗ LinearMap.mul' R K) =
      WithConv.toConv ((WithConv.toConv f * WithConv.toConv g).ofConv ∘ₗ LinearMap.mul' R K) :=
  ((mulCoalgHom (R := R) (K := K)).convPrecomp.map_mul (WithConv.toConv f)
    (WithConv.toConv g)).symm
end NormalizedOneCochain

namespace TwoCocycle
variable {R K : Type*} [CommRing R] [Ring K] [Bialgebra R K]

/-- Two normalized Hopf $2$-cocycles $\sigma, \tau$ on $K$ are **cohomologous via** $\gamma$ if
$\tau = (\gamma \otimes \gamma) * \sigma * (\gamma^{-1} \circ \mu_K)$ in convolution. -/
def CohomologousVia (γ : NormalizedOneCochain R K) (σ τ : TwoCocycle R K) : Prop :=
  WithConv.toConv τ.toLinearMap =
    WithConv.toConv (NormalizedOneCochain.tensorPair γ.toLinearMap) *
      WithConv.toConv σ.toLinearMap *
      WithConv.toConv (γ.inv ∘ₗ LinearMap.mul' R K)

theorem cohomologousVia_def (γ : NormalizedOneCochain R K) (σ τ : TwoCocycle R K) :
    CohomologousVia γ σ τ =
      (WithConv.toConv τ.toLinearMap =
        WithConv.toConv (NormalizedOneCochain.tensorPair γ.toLinearMap) *
          WithConv.toConv σ.toLinearMap *
          WithConv.toConv (γ.inv ∘ₗ LinearMap.mul' R K)) := rfl

/-- Two normalized Hopf $2$-cocycles $\sigma, \tau$ are **cohomologous** if they are cohomologous
via some normalized convolution-invertible $1$-cochain $\gamma$. -/
def Cohomologous (σ τ : TwoCocycle R K) : Prop :=
  ∃ γ : NormalizedOneCochain R K, CohomologousVia γ σ τ

@[simp, grind =] theorem cohomologous_iff (σ τ : TwoCocycle R K) :
    Cohomologous σ τ ↔ ∃ γ : NormalizedOneCochain R K, CohomologousVia γ σ τ := Iff.rfl

private theorem tensorPair_counit_eq_one :
    WithConv.toConv (NormalizedOneCochain.tensorPair (Coalgebra.counit (R := R) (A := K))) = 1 :=
  WithConv.ext <| TensorProduct.ext' fun x y ↦ by simp [TensorProduct.counit_tmul, mul_comm]

private theorem counit_comp_mul_eq_one :
    WithConv.toConv (Coalgebra.counit (R := R) (A := K) ∘ₗ LinearMap.mul' R K) = 1 :=
  WithConv.ext <| TensorProduct.ext' fun x y ↦ by
    simp [TensorProduct.counit_tmul, Bialgebra.counit_mul, mul_comm]

theorem CohomologousVia.refl (σ : TwoCocycle R K) :
    CohomologousVia (NormalizedOneCochain.trivial R K) σ σ := by
  rw [CohomologousVia, NormalizedOneCochain.trivial_toLinearMap, NormalizedOneCochain.trivial_inv,
    tensorPair_counit_eq_one, counit_comp_mul_eq_one, one_mul, mul_one]

theorem CohomologousVia.symm {γ : NormalizedOneCochain R K} {σ τ : TwoCocycle R K}
    (h : CohomologousVia γ σ τ) : CohomologousVia γ.symm τ σ := by
  rw [CohomologousVia, NormalizedOneCochain.symm_toLinearMap, NormalizedOneCochain.symm_inv, h]
  have hL : WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv) *
      WithConv.toConv (NormalizedOneCochain.tensorPair γ.toLinearMap) = 1 := by
    rw [NormalizedOneCochain.toConv_tensorPair_mul, ofConv_eq_counit γ.inv_convMul]
    exact tensorPair_counit_eq_one
  have hR : WithConv.toConv (γ.inv ∘ₗ LinearMap.mul' R K) *
      WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K) = 1 := by
    rw [NormalizedOneCochain.toConv_comp_mul_mul, ofConv_eq_counit γ.inv_convMul]
    exact counit_comp_mul_eq_one
  symm
  calc WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv) *
        (WithConv.toConv (NormalizedOneCochain.tensorPair γ.toLinearMap) *
          WithConv.toConv σ.toLinearMap * WithConv.toConv (γ.inv ∘ₗ LinearMap.mul' R K)) *
        WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K)
      = (WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv) *
          WithConv.toConv (NormalizedOneCochain.tensorPair γ.toLinearMap)) *
          WithConv.toConv σ.toLinearMap *
          (WithConv.toConv (γ.inv ∘ₗ LinearMap.mul' R K) *
          WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K)) := by simp only [mul_assoc]
    _ = WithConv.toConv σ.toLinearMap := by rw [hL, hR, one_mul, mul_one]

theorem CohomologousVia.trans {γ₁ γ₂ : NormalizedOneCochain R K} {σ τ ρ : TwoCocycle R K}
    (h₁ : CohomologousVia γ₁ σ τ) (h₂ : CohomologousVia γ₂ τ ρ) :
    CohomologousVia (γ₂.convMul γ₁) σ ρ := by
  rw [CohomologousVia, h₂, h₁, NormalizedOneCochain.convMul,
    ← NormalizedOneCochain.toConv_tensorPair_mul, ← NormalizedOneCochain.toConv_comp_mul_mul]
  simp only [mul_assoc]

/-- Cohomologousness of normalized Hopf $2$-cocycles is an equivalence relation. -/
theorem equivalence_cohomologous : Equivalence (Cohomologous (R := R) (K := K)) :=
  ⟨fun σ ↦ ⟨_, .refl σ⟩, fun ⟨_, h⟩ ↦ ⟨_, h.symm⟩, fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ ⟨_, h₁.trans h₂⟩⟩

/-- Gauge linear map $\psi_\gamma(x) = \sum \gamma(x_{(1)})\,x_{(2)}\,\gamma^{-1}(x_{(3)})$. -/
noncomputable def gaugeMap (γ : NormalizedOneCochain R K) : K →ₗ[R] K :=
  lSlice γ.toLinearMap ∘ₗ rSlice γ.inv

theorem gaugeMap_def (γ : NormalizedOneCochain R K) :
    gaugeMap γ = lSlice γ.toLinearMap ∘ₗ rSlice γ.inv := rfl

@[simp] theorem gaugeMap_one (γ : NormalizedOneCochain R K) : gaugeMap γ 1 = 1 := by
  simp [gaugeMap, lSlice, rSlice, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

theorem gaugeMap_comp_symm (γ : NormalizedOneCochain R K) :
    gaugeMap γ ∘ₗ gaugeMap γ.symm = LinearMap.id := by
  simp only [gaugeMap, NormalizedOneCochain.symm_toLinearMap, NormalizedOneCochain.symm_inv]
  have h1 : (lSlice γ.toLinearMap ∘ₗ rSlice γ.inv) ∘ₗ (lSlice γ.inv ∘ₗ rSlice γ.toLinearMap) =
      (lSlice γ.toLinearMap ∘ₗ lSlice γ.inv) ∘ₗ (rSlice γ.inv ∘ₗ rSlice γ.toLinearMap) := by
    calc (lSlice γ.toLinearMap ∘ₗ rSlice γ.inv) ∘ₗ (lSlice γ.inv ∘ₗ rSlice γ.toLinearMap)
        = lSlice γ.toLinearMap ∘ₗ (rSlice γ.inv ∘ₗ lSlice γ.inv) ∘ₗ rSlice γ.toLinearMap := by
          simp only [LinearMap.comp_assoc]
      _ = lSlice γ.toLinearMap ∘ₗ (lSlice γ.inv ∘ₗ rSlice γ.inv) ∘ₗ rSlice γ.toLinearMap := by
          rw [lSlice_rSlice_comm]
      _ = (lSlice γ.toLinearMap ∘ₗ lSlice γ.inv) ∘ₗ (rSlice γ.inv ∘ₗ rSlice γ.toLinearMap) := by
          simp only [LinearMap.comp_assoc]
  rw [h1, lSlice_comp, ofConv_eq_counit γ.inv_convMul, rSlice_comp,
    ofConv_eq_counit γ.inv_convMul]
  change lSlice Coalgebra.counit ∘ₗ rSlice Coalgebra.counit = LinearMap.id
  rw [lSlice_counit, rSlice_counit, LinearMap.comp_id]

/-- Gauge coalgebra automorphism $\psi_\gamma \colon K \to_c K$. -/
noncomputable def gaugeCoalgHom (γ : NormalizedOneCochain R K) : K →ₗc[R] K where
  toLinearMap := gaugeMap γ
  counit_comp := LinearMap.ext fun x ↦ by
    change Coalgebra.counit (lSlice γ.toLinearMap (rSlice γ.inv x)) = Coalgebra.counit x
    have h1 : Coalgebra.counit (R := R) (lSlice γ.toLinearMap (rSlice γ.inv x)) =
        γ.toLinearMap (rSlice γ.inv x) := by
      rw [lSlice_repr _ (ℛ R (rSlice γ.inv x)), map_sum]
      have hs := congrArg (γ.toLinearMap ∘ₗ (TensorProduct.rid R K).toLinearMap)
        (Coalgebra.sum_tmul_counit_eq (ℛ R (rSlice γ.inv x)))
      simp only [LinearMap.comp_apply, map_sum, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        map_smul, smul_eq_mul, one_mul] at hs
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hs
      rw [map_smul, smul_eq_mul, mul_comm]
    have h2 : γ.toLinearMap (rSlice γ.inv x) = Coalgebra.counit (R := R) x := by
      have hconv := LinearMap.congr_fun (ofConv_eq_counit γ.convMul_inv) x
      rw [(ℛ R x).convMul_apply] at hconv
      rw [rSlice_repr γ.inv (ℛ R x), map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hconv
      rw [map_smul, smul_eq_mul, mul_comm]
    exact h1.trans h2
  map_comp_comul := LinearMap.ext fun x ↦ by
    change TensorProduct.map (gaugeMap γ) (gaugeMap γ) (Coalgebra.comul x) =
      Coalgebra.comul (lSlice γ.toLinearMap (rSlice γ.inv x))
    symm
    have h1 : Coalgebra.comul (lSlice γ.toLinearMap (rSlice γ.inv x)) =
        TensorProduct.map (lSlice γ.toLinearMap) (rSlice γ.inv) (Coalgebra.comul x) := by
      rw [comul_lSlice, comul_rSlice]
      exact (LinearMap.congr_fun (TensorProduct.map_comp (lSlice γ.toLinearMap) LinearMap.id
        LinearMap.id (rSlice γ.inv)) (Coalgebra.comul x)).symm.trans
        (by rw [LinearMap.id_comp, LinearMap.comp_id])
    have h2 : TensorProduct.map (lSlice γ.toLinearMap) (rSlice γ.inv) (Coalgebra.comul x) =
        TensorProduct.map (lSlice γ.toLinearMap)
          (lSlice γ.toLinearMap ∘ₗ lSlice γ.inv ∘ₗ rSlice γ.inv) (Coalgebra.comul x) := by
      have hl : lSlice γ.toLinearMap ∘ₗ lSlice γ.inv = LinearMap.id := by
        rw [lSlice_comp, ofConv_eq_counit γ.inv_convMul]
        exact lSlice_counit
      rw [← LinearMap.comp_assoc, hl, LinearMap.id_comp]
    have h3 : TensorProduct.map (lSlice γ.toLinearMap)
          (lSlice γ.toLinearMap ∘ₗ lSlice γ.inv ∘ₗ rSlice γ.inv) (Coalgebra.comul x) =
        TensorProduct.map (gaugeMap γ) (gaugeMap γ) (Coalgebra.comul x) := by
      have hc1 : TensorProduct.map (lSlice γ.toLinearMap)
          (lSlice γ.toLinearMap ∘ₗ lSlice γ.inv ∘ₗ rSlice γ.inv) =
          TensorProduct.map (lSlice γ.toLinearMap) (lSlice γ.toLinearMap ∘ₗ rSlice γ.inv) ∘ₗ
            TensorProduct.map LinearMap.id (lSlice γ.inv) := by
        refine TensorProduct.ext' fun a b ↦ ?_
        change lSlice γ.toLinearMap a ⊗ₜ[R]
          lSlice γ.toLinearMap (lSlice γ.inv (rSlice γ.inv b)) =
          lSlice γ.toLinearMap a ⊗ₜ[R]
            lSlice γ.toLinearMap (rSlice γ.inv (lSlice γ.inv b))
        rw [← LinearMap.comp_apply (rSlice γ.inv), ← lSlice_rSlice_comm]; rfl
      have hc2 :
          TensorProduct.map (lSlice γ.toLinearMap) (lSlice γ.toLinearMap ∘ₗ rSlice γ.inv) ∘ₗ
            TensorProduct.map (rSlice γ.inv) LinearMap.id =
            TensorProduct.map (gaugeMap γ) (gaugeMap γ) :=
        TensorProduct.ext' fun _ _ ↦ rfl
      rw [hc1, LinearMap.comp_apply, ← rSlice_left_eq_lSlice_right, ← LinearMap.comp_apply, hc2]
    exact h1.trans (h2.trans h3)

@[grind =] theorem gaugeCoalgHom_toLinearMap (γ : NormalizedOneCochain R K) :
    (gaugeCoalgHom γ).toLinearMap = gaugeMap γ := rfl

@[simp, grind =] theorem gaugeCoalgHom_apply (γ : NormalizedOneCochain R K) (x : K) :
    gaugeCoalgHom γ x = gaugeMap γ x := rfl

theorem deformedMulMap_eq_slices (σ : TwoCocycle R K) :
    CocycleDeform.deformedMulMap σ =
      LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap ∘ₗ rSlice σ.inv :=
  TensorProduct.ext' fun x y ↦ by
    rw [CocycleDeform.deformedMulMap_tmul_repr σ (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).right i))
      (ℛ R y) (fun j ↦ ℛ R ((ℛ R y).right j))]
    have hc := LinearMap.congr_fun (lSlice_rSlice_comm σ.toLinearMap σ.inv) (x ⊗ₜ[R] y)
    simp only [LinearMap.comp_apply] at hc ⊢; rw [hc, lSlice_repr _ ((ℛ R x).tmul (ℛ R y))]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rSlice_repr _ ((ℛ R ((ℛ R x).right i)).tmul (ℛ R ((ℛ R y).right j)))]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, map_sum, map_smul, Finset.smul_sum, LinearMap.mul'_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul,
        TwoCocycle.toLinearMap_apply]

private theorem map_lSlice_self (f : K →ₗ[R] R) :
    TensorProduct.map (lSlice f) (lSlice f) = lSlice (NormalizedOneCochain.tensorPair f) :=
  TensorProduct.ext' fun x y ↦ by
    rw [TensorProduct.map_tmul, lSlice_repr f (ℛ R x), lSlice_repr f (ℛ R y),
      lSlice_repr _ ((ℛ R x).tmul (ℛ R y)), TensorProduct.sum_tmul]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, TensorProduct.tmul_sum, NormalizedOneCochain.tensorPair_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      TensorProduct.smul_tmul_smul ..

private theorem map_rSlice_self (f : K →ₗ[R] R) :
    TensorProduct.map (rSlice f) (rSlice f) = rSlice (NormalizedOneCochain.tensorPair f) :=
  TensorProduct.ext' fun x y ↦ by
    rw [TensorProduct.map_tmul, rSlice_repr f (ℛ R x), rSlice_repr f (ℛ R y),
      rSlice_repr _ ((ℛ R x).tmul (ℛ R y)), TensorProduct.sum_tmul]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, TensorProduct.tmul_sum, NormalizedOneCochain.tensorPair_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      TensorProduct.smul_tmul_smul ..

private theorem algebraLinearMap_self_comp_counit :
    Algebra.linearMap R R ∘ₗ Coalgebra.counit (R := R) (A := K) = Coalgebra.counit :=
  LinearMap.ext fun _ ↦ by simp

private theorem cohomologousVia_mul_right {γ : NormalizedOneCochain R K} {σ τ : TwoCocycle R K}
    (h : CohomologousVia γ σ τ) :
    WithConv.toConv τ.toLinearMap * WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K) =
      WithConv.toConv (NormalizedOneCochain.tensorPair γ.toLinearMap) *
        WithConv.toConv σ.toLinearMap := by
  rw [h, mul_assoc, NormalizedOneCochain.toConv_comp_mul_mul, ofConv_eq_counit γ.inv_convMul,
    algebraLinearMap_self_comp_counit, counit_comp_mul_eq_one, mul_one]

private theorem cohomologousVia_inv {γ : NormalizedOneCochain R K} {σ τ : TwoCocycle R K}
    (h : CohomologousVia γ σ τ) :
    WithConv.toConv τ.inv =
      WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K) * WithConv.toConv σ.inv *
        WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv) := by
  have hr : WithConv.toConv τ.toLinearMap *
      (WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K) * WithConv.toConv σ.inv *
        WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv)) = 1 := by
    calc _ = (WithConv.toConv τ.toLinearMap *
            WithConv.toConv (γ.toLinearMap ∘ₗ LinearMap.mul' R K)) *
          WithConv.toConv σ.inv * WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv) := by
            simp only [mul_assoc]
      _ = 1 := by
        rw [cohomologousVia_mul_right h, mul_assoc _ (WithConv.toConv σ.toLinearMap),
          σ.convMul_inv, mul_one, NormalizedOneCochain.toConv_tensorPair_mul,
          ofConv_eq_counit γ.convMul_inv, algebraLinearMap_self_comp_counit]
        exact tensorPair_counit_eq_one
  have hl := congrArg (WithConv.toConv τ.inv * ·) hr
  rw [mul_one, ← mul_assoc (WithConv.toConv τ.inv), τ.inv_convMul, one_mul] at hl
  exact hl.symm

private theorem cohomologousVia_inv_mul_left {γ : NormalizedOneCochain R K} {σ τ : TwoCocycle R K}
    (h : CohomologousVia γ σ τ) :
    WithConv.toConv (γ.inv ∘ₗ LinearMap.mul' R K) * WithConv.toConv τ.inv =
      WithConv.toConv σ.inv * WithConv.toConv (NormalizedOneCochain.tensorPair γ.inv) := by
  rw [cohomologousVia_inv h, ← mul_assoc, ← mul_assoc, NormalizedOneCochain.toConv_comp_mul_mul,
    ofConv_eq_counit γ.inv_convMul, algebraLinearMap_self_comp_counit, counit_comp_mul_eq_one,
    one_mul]

private theorem gaugeMap_mul {γ : NormalizedOneCochain R K} {σ τ : TwoCocycle R K}
    (h : CohomologousVia γ σ τ) :
    gaugeMap γ ∘ₗ CocycleDeform.deformedMulMap τ =
      CocycleDeform.deformedMulMap σ ∘ₗ TensorProduct.map (gaugeMap γ) (gaugeMap γ) := by
  have hmL : lSlice γ.toLinearMap ∘ₗ LinearMap.mul' R K =
      LinearMap.mul' R K ∘ₗ lSlice (γ.toLinearMap ∘ₗ LinearMap.mul' R K) :=
    lSlice_coalgHom (NormalizedOneCochain.mulCoalgHom (R := R) (K := K)) γ.toLinearMap
  have hmR : rSlice γ.inv ∘ₗ LinearMap.mul' R K =
      LinearMap.mul' R K ∘ₗ rSlice (γ.inv ∘ₗ LinearMap.mul' R K) :=
    rSlice_coalgHom (NormalizedOneCochain.mulCoalgHom (R := R) (K := K)) γ.inv
  have h1 : lSlice (γ.toLinearMap ∘ₗ LinearMap.mul' R K) ∘ₗ lSlice τ.toLinearMap =
      lSlice σ.toLinearMap ∘ₗ lSlice (NormalizedOneCochain.tensorPair γ.toLinearMap) := by
    rw [lSlice_comp, lSlice_comp, cohomologousVia_mul_right h]
  have h2 : rSlice (γ.inv ∘ₗ LinearMap.mul' R K) ∘ₗ rSlice τ.inv =
      rSlice σ.inv ∘ₗ rSlice (NormalizedOneCochain.tensorPair γ.inv) := by
    rw [rSlice_comp, rSlice_comp, cohomologousVia_inv_mul_left h]
  calc gaugeMap γ ∘ₗ CocycleDeform.deformedMulMap τ
      = lSlice γ.toLinearMap ∘ₗ (rSlice γ.inv ∘ₗ LinearMap.mul' R K) ∘ₗ
          lSlice τ.toLinearMap ∘ₗ rSlice τ.inv := by
        simp only [gaugeMap_def, deformedMulMap_eq_slices, LinearMap.comp_assoc]
    _ = (lSlice γ.toLinearMap ∘ₗ LinearMap.mul' R K) ∘ₗ
          (rSlice (γ.inv ∘ₗ LinearMap.mul' R K) ∘ₗ lSlice τ.toLinearMap) ∘ₗ rSlice τ.inv := by
        rw [hmR]; simp only [LinearMap.comp_assoc]
    _ = LinearMap.mul' R K ∘ₗ
          (lSlice (γ.toLinearMap ∘ₗ LinearMap.mul' R K) ∘ₗ lSlice τ.toLinearMap) ∘ₗ
          (rSlice (γ.inv ∘ₗ LinearMap.mul' R K) ∘ₗ rSlice τ.inv) := by
        rw [hmL, ← lSlice_rSlice_comm]; simp only [LinearMap.comp_assoc]
    _ = LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap ∘ₗ
          (lSlice (NormalizedOneCochain.tensorPair γ.toLinearMap) ∘ₗ rSlice σ.inv) ∘ₗ
          rSlice (NormalizedOneCochain.tensorPair γ.inv) := by
        rw [h1, h2]; simp only [LinearMap.comp_assoc]
    _ = (LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap ∘ₗ rSlice σ.inv) ∘ₗ
          (lSlice (NormalizedOneCochain.tensorPair γ.toLinearMap) ∘ₗ
            rSlice (NormalizedOneCochain.tensorPair γ.inv)) := by
        rw [lSlice_rSlice_comm]; simp only [LinearMap.comp_assoc]
    _ = CocycleDeform.deformedMulMap σ ∘ₗ TensorProduct.map (gaugeMap γ) (gaugeMap γ) := by
        rw [← deformedMulMap_eq_slices, ← map_lSlice_self, ← map_rSlice_self,
          ← TensorProduct.map_comp]; rfl

/-- Gauge $R$-bialgebra isomorphism $\psi_\gamma \colon K^\tau \simeq_{\mathrm{bialg}} K^\sigma$
for cohomologous Hopf $2$-cocycles $\tau$ and $\sigma$. -/
noncomputable def gaugeBialgEquiv {γ : NormalizedOneCochain R K} {σ τ : TwoCocycle R K}
    (h : CohomologousVia γ σ τ) : CocycleDeform τ ≃ₐc[R] CocycleDeform σ :=
  let mkHom : ∀ {γ' : NormalizedOneCochain R K} {σ' τ' : TwoCocycle R K},
      CohomologousVia γ' σ' τ' → (CocycleDeform τ' →ₐc[R] CocycleDeform σ') := fun {γ' σ' τ'} h' ↦
    let fCoalg : CocycleDeform τ' →ₗc[R] CocycleDeform σ' :=
      ((CocycleDeform.coalgEquiv σ').symm.toCoalgHom.comp (gaugeCoalgHom γ')).comp
        (CocycleDeform.coalgEquiv τ').toCoalgHom
    let fAlg : CocycleDeform τ' →ₐ[R] CocycleDeform σ' := AlgHom.ofLinearMap fCoalg.toLinearMap
      (CocycleDeform.ext (gaugeMap_one γ')) fun x y ↦ CocycleDeform.ext <| by
        change gaugeMap γ' (CocycleDeform.deformedMulMap τ' (x.ofDeform ⊗ₜ[R] y.ofDeform)) =
          CocycleDeform.deformedMulMap σ' (gaugeMap γ' x.ofDeform ⊗ₜ[R] gaugeMap γ' y.ofDeform)
        simpa using LinearMap.congr_fun (gaugeMap_mul h') (x.ofDeform ⊗ₜ[R] y.ofDeform)
    BialgHom.ofAlgHom fAlg
      (AlgHom.toLinearMap_injective (by
        change Coalgebra.counit ∘ₗ fCoalg.toLinearMap = Coalgebra.counit
        exact fCoalg.counit_comp))
      (AlgHom.toLinearMap_injective (by
        change TensorProduct.map fCoalg.toLinearMap fCoalg.toLinearMap ∘ₗ Coalgebra.comul =
          Coalgebra.comul ∘ₗ fCoalg.toLinearMap
        exact fCoalg.map_comp_comul))
  BialgEquiv.ofBialgHom (mkHom h) (mkHom h.symm)
    (BialgHom.ext fun x ↦ CocycleDeform.ext <| LinearMap.congr_fun (gaugeMap_comp_symm γ) x.1)
    (BialgHom.ext fun x ↦
      CocycleDeform.ext <| LinearMap.congr_fun (gaugeMap_comp_symm γ.symm) x.1)

@[simp, grind =] theorem ofDeform_gaugeBialgEquiv {γ : NormalizedOneCochain R K}
    {σ τ : TwoCocycle R K} (h : CohomologousVia γ σ τ) (x : CocycleDeform τ) :
    (gaugeBialgEquiv h x).ofDeform = gaugeMap γ x.ofDeform := rfl
end TwoCocycle

end HopfAlgebra
