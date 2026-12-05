module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import Mathlib.Data.Finset.NatAntidiagonal

import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The Loday–Ronco Eulerian Idempotent and Reduced Deconcatenation

This module constructs the Loday–Ronco Eulerian idempotent on connected coalgebras over associative
nonunital algebras, proves the antidiagonal product and coproduct recurrences of
$\Psi_k = \mu^{(k)} \circ \Delta^{(k)}$, establishes primitive retraction, product annihilation,
convolution-power decomposition, and primitive-power filtration generation on connected Loday–Ronco
nonunital infinitesimal bialgebras, and equips $R[\mathbb{N}_+]$ with reduced deconcatenation.

## Main declarations

- `InfinitesimalBialgebra.eulerianPartialSum`, `InfinitesimalBialgebra.eulerianIdempotent`,
  `InfinitesimalBialgebra.eulerianConvPow`, `InfinitesimalBialgebra.primPow`,
  `InfinitesimalBialgebra.eulerianIdempotentPrim`: partial Eulerian sums, the Eulerian idempotent,
  convolution powers, primitive-power submodules, and the primitive corestriction.
- `InfinitesimalBialgebra.iteratedMulComul_succ_mul`,
  `InfinitesimalBialgebra.comul_comp_iteratedMulComul_succ`,
  `InfinitesimalBialgebra.eulerianIdempotent_mul_eq_zero`,
  `InfinitesimalBialgebra.range_eulerianIdempotent`,
  `InfinitesimalBialgebra.primFiltration_eq_biSup_primPow`,
  `InfinitesimalBialgebra.iSup_primPow_eq_top`: rigidity, retraction, and filtration generation.
- `InfinitesimalBialgebra.PNatDeconcat`, `InfinitesimalBialgebra.basisElem`,
  `InfinitesimalBialgebra.deconcatComul`,
  `InfinitesimalBialgebra.isNonUnitalInfinitesimalBialgebra_deconcatComul`,
  `InfinitesimalBialgebra.isConnectedCoalgebra_deconcatComul`: $R[\mathbb{N}_+]$ with reduced
  deconcatenation.
-/

@[expose] public section

open scoped TensorProduct

namespace InfinitesimalBialgebra
section EulerianDefs
variable {K H : Type*} [CommRing K] [NonUnitalRing H] [Module K H]
  [IsScalarTower K H H] [SMulCommClass K H H]

/-- The $N$-th partial Eulerian sum $E_N = \sum_{k=0}^{N-1} (-1)^k \Psi_k \in \mathrm{End}_K(H)$. -/
def eulerianPartialSum (Δ : H →ₗ[K] H ⊗[K] H) (N : ℕ) : H →ₗ[K] H :=
  ∑ k ∈ Finset.range N, (-1 : K) ^ k • iteratedMulComul Δ k

/-- Definitional unfolding of `InfinitesimalBialgebra.eulerianPartialSum`. -/
theorem eulerianPartialSum_def (Δ : H →ₗ[K] H ⊗[K] H) (N : ℕ) :
    eulerianPartialSum Δ N = ∑ k ∈ Finset.range N, (-1 : K) ^ k • iteratedMulComul Δ k := rfl

/-- The $0$-th partial Eulerian sum `eulerianPartialSum Δ 0` is `0`. -/
@[simp, grind =] theorem eulerianPartialSum_zero (Δ : H →ₗ[K] H ⊗[K] H) :
    eulerianPartialSum Δ 0 = 0 := by simp [eulerianPartialSum_def]

/-- Step recurrence $E_{N+1} = E_N + (-1)^N \Psi_N$ for partial Eulerian sums. -/
theorem eulerianPartialSum_succ (Δ : H →ₗ[K] H ⊗[K] H) (N : ℕ) :
    eulerianPartialSum Δ (N + 1) =
      eulerianPartialSum Δ N + (-1 : K) ^ N • iteratedMulComul Δ N := by
  rw [eulerianPartialSum_def, Finset.sum_range_succ, ← eulerianPartialSum_def]

/-- The first partial Eulerian sum `eulerianPartialSum Δ 1` is `LinearMap.id`. -/
@[simp, grind =] theorem eulerianPartialSum_one (Δ : H →ₗ[K] H ⊗[K] H) :
    eulerianPartialSum Δ 1 = LinearMap.id := by
  rw [eulerianPartialSum_succ, eulerianPartialSum_zero, zero_add, pow_zero, one_smul,
    iteratedMulComul_zero]

/-- Pointwise evaluation of `eulerianPartialSum Δ N` as the alternating sum
`∑ k ∈ Finset.range N, (-1 : K) ^ k • iteratedMulComul Δ k x`. -/
theorem eulerianPartialSum_apply (Δ : H →ₗ[K] H ⊗[K] H) (N : ℕ) (x : H) :
    eulerianPartialSum Δ N x = ∑ k ∈ Finset.range N, (-1 : K) ^ k • iteratedMulComul Δ k x := by
  simp [eulerianPartialSum_def, LinearMap.sum_apply]

/-- If $x \in F_p H$ and $p \le q$, the partial Eulerian sums $E_q(x)$ and $E_p(x)$ coincide. -/
theorem eulerianPartialSum_eq_of_mem_primFiltration_of_le (Δ : H →ₗ[K] H ⊗[K] H)
    {p q : ℕ} {x : H} (hx : x ∈ primFiltration Δ p) (hpq : p ≤ q) :
    eulerianPartialSum Δ q x = eulerianPartialSum Δ p x := by
  rw [eulerianPartialSum_apply, eulerianPartialSum_apply]
  refine (Finset.sum_subset (Finset.range_mono hpq) fun k _ hkp ↦ ?_).symm
  rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ hx (not_lt.1 (Finset.mem_range.not.mp hkp)),
    smul_zero]

/-- On $x \in F_p H \cap F_q H$, the partial Eulerian sum $E_p(x)$ is independent of $p$. -/
theorem eulerianPartialSum_eq_of_mem_primFiltration (Δ : H →ₗ[K] H ⊗[K] H)
    {p q : ℕ} {x : H} (hxp : x ∈ primFiltration Δ p) (hxq : x ∈ primFiltration Δ q) :
    eulerianPartialSum Δ p x = eulerianPartialSum Δ q x :=
  (eulerianPartialSum_eq_of_mem_primFiltration_of_le Δ hxp (le_max_left p q)).symm.trans
    (eulerianPartialSum_eq_of_mem_primFiltration_of_le Δ hxq (le_max_right p q))

private lemma eulerianPartialSum_choose_eq {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) {p : ℕ} {x : H} (hx : x ∈ primFiltration Δ p) :
    eulerianPartialSum Δ ((isConnectedCoalgebra_iff Δ).1 hconn x).choose x =
      eulerianPartialSum Δ p x :=
  eulerianPartialSum_eq_of_mem_primFiltration Δ ((isConnectedCoalgebra_iff Δ).1 hconn x).choose_spec
    hx

/-- The Loday–Ronco Eulerian idempotent $e : H \to_K H$ on a connected coalgebra $(H, \Delta)$ over
an associative nonunital $K$-algebra $H$, sending $x \in F_p H$ to $E_p(x)$. -/
noncomputable def eulerianIdempotent {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ) :
    H →ₗ[K] H where
  toFun x := eulerianPartialSum Δ ((isConnectedCoalgebra_iff Δ).1 hconn x).choose x
  map_add' x y := by
    obtain ⟨px, hpx⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
    obtain ⟨py, hpy⟩ := (isConnectedCoalgebra_iff Δ).1 hconn y
    have hx : x ∈ primFiltration Δ (max px py) := primFiltration_mono Δ (le_max_left px py) hpx
    have hy : y ∈ primFiltration Δ (max px py) := primFiltration_mono Δ (le_max_right px py) hpy
    rw [eulerianPartialSum_choose_eq hconn (Submodule.add_mem _ hx hy),
      eulerianPartialSum_choose_eq hconn hx, eulerianPartialSum_choose_eq hconn hy, map_add]
  map_smul' r x := by
    obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
    rw [eulerianPartialSum_choose_eq hconn (Submodule.smul_mem _ r hp),
      eulerianPartialSum_choose_eq hconn hp, map_smul, RingHom.id_apply]

/-- Pointwise defining formula of `InfinitesimalBialgebra.eulerianIdempotent` via a filtration
witness from `hconn`. -/
theorem eulerianIdempotent_def {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ) (x : H) :
    eulerianIdempotent hconn x =
      eulerianPartialSum Δ ((isConnectedCoalgebra_iff Δ).1 hconn x).choose x := rfl

/-- On any element $x \in F_p H$, `eulerianIdempotent` agrees with $E_p(x)$. -/
theorem eulerianIdempotent_eq_eulerianPartialSum {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) {p : ℕ} {x : H} (hx : x ∈ primFiltration Δ p) :
    eulerianIdempotent hconn x = eulerianPartialSum Δ p x := eulerianPartialSum_choose_eq hconn hx

/-- The $(k+1)$-st convolution power $e^{\star (k+1)} = \mu^{(k)} \circ e^{\otimes (k+1)} \circ
\Delta^{(k)} \in \mathrm{End}_K(H)$ of `InfinitesimalBialgebra.eulerianIdempotent`. -/
noncomputable def eulerianConvPow {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ)
    (k : ℕ) : H →ₗ[K] H :=
  iteratedMul K H k ∘ₗ iteratedTensorMap (eulerianIdempotent hconn) k ∘ₗ iteratedComul Δ k

/-- Definitional composition formula for `InfinitesimalBialgebra.eulerianConvPow`. -/
theorem eulerianConvPow_def {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ) (k : ℕ) :
    eulerianConvPow hconn k = iteratedMul K H k ∘ₗ
      iteratedTensorMap (eulerianIdempotent hconn) k ∘ₗ iteratedComul Δ k := rfl

/-- Evaluating `eulerianConvPow hconn k` at `x : H` applies `iteratedMul`,
`iteratedTensorMap (eulerianIdempotent hconn) k`, and `iteratedComul`. -/
@[simp, grind =] theorem eulerianConvPow_apply {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) (k : ℕ) (x : H) : eulerianConvPow hconn k x =
  iteratedMul K H k (iteratedTensorMap (eulerianIdempotent hconn) k (iteratedComul Δ k x)) := rfl

/-- The convolution power `eulerianConvPow hconn 0` equals `eulerianIdempotent hconn`. -/
@[simp, grind =] theorem eulerianConvPow_zero {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) : eulerianConvPow hconn 0 = eulerianIdempotent hconn := by
  ext x; simp [eulerianConvPow_def]

/-- Right binary-convolution step $e^{\star (k+2)} = e^{\star (k+1)} \star e$. -/
theorem eulerianConvPow_succ {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ) (k : ℕ) :
    eulerianConvPow hconn (k + 1) =
      convMul Δ (eulerianConvPow hconn k) (eulerianIdempotent hconn) := by
  have hmap : (iteratedMul K H k).rTensor H ∘ₗ
      TensorProduct.map (iteratedTensorMap (eulerianIdempotent hconn) k)
        (eulerianIdempotent hconn) ∘ₗ (iteratedComul Δ k).rTensor H =
        TensorProduct.map (eulerianConvPow hconn k) (eulerianIdempotent hconn) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hmap (Δ x)
  simp only [eulerianConvPow_apply, iteratedMul_succ, iteratedTensorMap_succ, iteratedComul_succ,
    convMul_apply, LinearMap.comp_apply] at hx ⊢
  rw [hx]

/-- When $\Delta$ is coassociative, $e^{\star (k+2)} = e \star e^{\star (k+1)}$ equals left binary
convolution with `InfinitesimalBialgebra.eulerianIdempotent`. -/
theorem eulerianConvPow_succ_eq_convMulLeft {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (hconn : IsConnectedCoalgebra Δ) (k : ℕ) :
    eulerianConvPow hconn (k + 1) =
      convMul Δ (eulerianIdempotent hconn) (eulerianConvPow hconn k) := by
  induction k with
  | zero => rw [eulerianConvPow_succ, eulerianConvPow_zero]
  | succ k ih =>
    conv_lhs => rw [eulerianConvPow_succ, ih]
    rw [hΔ.convMul_assoc, ← eulerianConvPow_succ]

/-- Iterated primitive-power submodules $\mathrm{Prim}(H)^{\cdot (k+1)}$, defined recursively by
$\mathrm{Prim}(H)^{\cdot 1} = \mathrm{Prim}(H)$ and
$\mathrm{Prim}(H)^{\cdot (k+2)} = \mathrm{Prim}(H)^{\cdot (k+1)} \cdot \mathrm{Prim}(H)$. -/
def primPow (Δ : H →ₗ[K] H ⊗[K] H) : ℕ → Submodule K H
  | 0 => prim Δ
  | k + 1 => Submodule.map₂ (LinearMap.mul K H) (primPow Δ k) (prim Δ)

/-- Definitional recursive formula for `InfinitesimalBialgebra.primPow`. -/
theorem primPow_def (Δ : H →ₗ[K] H ⊗[K] H) (k : ℕ) :
    primPow Δ k = match k with
      | 0 => prim Δ
      | k + 1 => Submodule.map₂ (LinearMap.mul K H) (primPow Δ k) (prim Δ) := by cases k <;> rfl

/-- The $0$-th primitive-power submodule `primPow Δ 0` is `prim Δ`. -/
@[simp, grind =] theorem primPow_zero (Δ : H →ₗ[K] H ⊗[K] H) : primPow Δ 0 = prim Δ := rfl

/-- Recursive step $\mathrm{Prim}(H)^{\cdot (k+2)} = \mathrm{Prim}(H)^{\cdot (k+1)} \cdot
\mathrm{Prim}(H)$ for `InfinitesimalBialgebra.primPow`. -/
theorem primPow_succ (Δ : H →ₗ[K] H ⊗[K] H) (k : ℕ) :
    primPow Δ (k + 1) = Submodule.map₂ (LinearMap.mul K H) (primPow Δ k) (prim Δ) := rfl
end EulerianDefs

section Rigidity
variable {K H : Type*} [CommRing K] [NonUnitalRing H] [Module K H]
  [IsScalarTower K H H] [SMulCommClass K H H]
private lemma mul'_rTensor_lTensor_mulRight (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) (x y : H) :
    LinearMap.mul' K H (f.rTensor H ((LinearMap.mulRight K y).lTensor H (Δ x))) =
      convMulRight Δ f x * y :=
  LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc] :
    LinearMap.mul' K H ∘ₗ f.rTensor H ∘ₗ (LinearMap.mulRight K y).lTensor H =
      LinearMap.mulRight K y ∘ₗ LinearMap.mul' K H ∘ₗ f.rTensor H) (Δ x)

private lemma mul'_rTensor_rTensor_mulLeft (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) (x y : H) :
    LinearMap.mul' K H (f.rTensor H ((LinearMap.mulLeft K x).rTensor H (Δ y))) =
      convMulRight Δ (f ∘ₗ LinearMap.mulLeft K x) y := by
  rw [convMulRight_apply, LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- Antidiagonal product recurrence $\Psi_{k+1}(x \cdot y) = \sum_{i+j=k+1} \Psi_i(x) \cdot
\Psi_j(y) + \sum_{i+j=k} \Psi_i(x) \cdot \Psi_j(y)$ in any Loday–Ronco nonunital infinitesimal
bialgebra. -/
theorem iteratedMulComul_succ_mul {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (k : ℕ) (x y : H) :
    iteratedMulComul Δ (k + 1) (x * y) =
      (∑ ij ∈ Finset.antidiagonal (k + 1), iteratedMulComul Δ ij.1 x * iteratedMulComul Δ ij.2 y) +
      ∑ ij ∈ Finset.antidiagonal k, iteratedMulComul Δ ij.1 x * iteratedMulComul Δ ij.2 y := by
  induction k generalizing x y with
  | zero =>
    rw [iteratedMulComul_succ, convMulRight_apply, hLR.comul_mul, map_add, map_add, map_add,
      map_add, mul'_rTensor_rTensor_mulLeft, mul'_rTensor_lTensor_mulRight]
    have hL : iteratedMulComul Δ 0 ∘ₗ LinearMap.mulLeft K x =
        LinearMap.mulLeft K x ∘ₗ iteratedMulComul Δ 0 := by rw [iteratedMulComul_zero]; rfl
    rw [hL, convMulRight_comp_mulLeft, ← iteratedMulComul_succ]
    conv_rhs => rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [iteratedMulComul_zero, LinearMap.id_apply, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply]; abel
  | succ k ih =>
    rw [iteratedMulComul_succ Δ (k + 1), convMulRight_apply, hLR.comul_mul, map_add, map_add,
      map_add, map_add, mul'_rTensor_rTensor_mulLeft, mul'_rTensor_lTensor_mulRight,
      ← iteratedMulComul_succ Δ (k + 1)]
    have hcomp : iteratedMulComul Δ (k + 1) ∘ₗ LinearMap.mulLeft K x =
        (∑ ij ∈ Finset.antidiagonal (k + 1),
          LinearMap.mulLeft K (iteratedMulComul Δ ij.1 x) ∘ₗ iteratedMulComul Δ ij.2) +
        ∑ ij ∈ Finset.antidiagonal k,
          LinearMap.mulLeft K (iteratedMulComul Δ ij.1 x) ∘ₗ iteratedMulComul Δ ij.2 := by
      ext z; simpa [LinearMap.sum_apply] using ih x z
    rw [hcomp, convMulRight_add, convMulRight_sum, convMulRight_sum]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, convMulRight_comp_mulLeft,
      ← iteratedMulComul_succ, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    have h1 := Finset.Nat.sum_antidiagonal_succ' (n := k + 1)
      (f := fun ij ↦ iteratedMulComul Δ ij.1 x * iteratedMulComul Δ ij.2 y)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := k)
      (f := fun ij ↦ iteratedMulComul Δ ij.1 x * iteratedMulComul Δ ij.2 y)
    conv_rhs => rw [h1, h2]
    simp only [iteratedMulComul_zero, LinearMap.id_apply]; abel

private def rightAssocMulOp (Δ : H →ₗ[K] H ⊗[K] H) :
    (H →ₗ[K] H ⊗[K] H) →ₗ[K] (H →ₗ[K] H ⊗[K] H) where
  toFun g := (LinearMap.mul' K H).lTensor H ∘ₗ (TensorProduct.assoc K H H H).toLinearMap ∘ₗ
    g.rTensor H ∘ₗ Δ
  map_add' _ _ := by ext x; simp [LinearMap.rTensor_add]
  map_smul' _ _ := by ext x; simp [LinearMap.rTensor_smul]

private lemma comul_comp_convMulRight {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (f : H →ₗ[K] H) :
    Δ ∘ₗ convMulRight Δ f = TensorProduct.map (convMulRight Δ f) (iteratedMulComul Δ 0) ∘ₗ Δ +
      rightAssocMulOp Δ (Δ ∘ₗ f) + TensorProduct.map f (iteratedMulComul Δ 0) ∘ₗ Δ := by
  let L₁ := (LinearMap.mul' K H).rTensor H ∘ₗ (TensorProduct.assoc K H H H).symm.toLinearMap ∘ₗ
    TensorProduct.map f Δ
  have hstep : Δ ∘ₗ LinearMap.mul' K H ∘ₗ f.rTensor H = L₁ +
      ((LinearMap.mul' K H).lTensor H ∘ₗ (TensorProduct.assoc K H H H).toLinearMap ∘ₗ
        (Δ ∘ₗ f).rTensor H) + f.rTensor H := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, hLR.comul_mul]; congr 2
    · exact (LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ rfl :
        (LinearMap.mul' K H).rTensor H ∘ₗ (TensorProduct.assoc K H H H).symm.toLinearMap ∘ₗ
          TensorProduct.mk K H (H ⊗[K] H) (f a) = (LinearMap.mulLeft K (f a)).rTensor H) (Δ b)).symm
    · exact (LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ rfl :
        (LinearMap.mul' K H).lTensor H ∘ₗ (TensorProduct.assoc K H H H).toLinearMap ∘ₗ
          (TensorProduct.mk K (H ⊗[K] H) H).flip b = (LinearMap.mulRight K b).lTensor H)
        (Δ (f a))).symm
  have hL₁ : L₁ ∘ₗ Δ = TensorProduct.map (convMulRight Δ f) (iteratedMulComul Δ 0) ∘ₗ Δ := by
    have hmap : TensorProduct.map f Δ = f.rTensor (H ⊗[K] H) ∘ₗ Δ.lTensor H :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have h3 : (LinearMap.mul' K H).rTensor H ∘ₗ (TensorProduct.assoc K H H H).symm.toLinearMap ∘ₗ
        f.rTensor (H ⊗[K] H) ∘ₗ (TensorProduct.assoc K H H H).toLinearMap =
          (LinearMap.mul' K H ∘ₗ f.rTensor H).rTensor H :=
      TensorProduct.ext_threefold fun _ _ _ ↦ rfl
    have hr : (LinearMap.mul' K H ∘ₗ f.rTensor H).rTensor H ∘ₗ Δ.rTensor H =
        TensorProduct.map (LinearMap.mul' K H ∘ₗ f.rTensor H ∘ₗ Δ) LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ rfl
    refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun h3 (Δ.rTensor H (Δ x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLR.isCoassociativeComul.apply x] at hx
    simpa only [L₁, hmap, convMulRight_def, iteratedMulComul_zero, LinearMap.comp_apply,
      LinearEquiv.coe_coe] using hx.trans (LinearMap.congr_fun hr (Δ x))
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hstep (Δ x); have hx1 := LinearMap.congr_fun hL₁ x
  simp only [convMulRight_def, iteratedMulComul_zero, LinearMap.comp_apply, LinearMap.add_apply]
    at hx hx1 ⊢
  rw [hx, hx1]; rfl

/-- Antidiagonal coproduct recurrence $\Delta \circ \Psi_{k+1} = \sum_{i+j=k+1} (\Psi_i \otimes
\Psi_j) \circ \Delta + \sum_{i+j=k} (\Psi_i \otimes \Psi_j) \circ \Delta$ in any Loday–Ronco
nonunital infinitesimal bialgebra. -/
theorem comul_comp_iteratedMulComul_succ {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (k : ℕ) :
    Δ ∘ₗ iteratedMulComul Δ (k + 1) =
      (∑ ij ∈ Finset.antidiagonal (k + 1),
        TensorProduct.map (iteratedMulComul Δ ij.1) (iteratedMulComul Δ ij.2) ∘ₗ Δ) +
      ∑ ij ∈ Finset.antidiagonal k,
        TensorProduct.map (iteratedMulComul Δ ij.1) (iteratedMulComul Δ ij.2) ∘ₗ Δ := by
  have hOp (i j : ℕ) :
      rightAssocMulOp Δ (TensorProduct.map (iteratedMulComul Δ i) (iteratedMulComul Δ j) ∘ₗ Δ) =
        TensorProduct.map (iteratedMulComul Δ i) (iteratedMulComul Δ (j + 1)) ∘ₗ Δ :=
    (hLR.isCoassociativeComul.lTensor_mul'_assoc_rTensor_map _ _).trans
      (by rw [← iteratedMulComul_succ])
  induction k with
  | zero =>
    rw [iteratedMulComul_succ, comul_comp_convMulRight hLR, ← iteratedMulComul_succ]
    have h0 : Δ ∘ₗ iteratedMulComul Δ 0 =
        TensorProduct.map (iteratedMulComul Δ 0) (iteratedMulComul Δ 0) ∘ₗ Δ := by
      rw [iteratedMulComul_zero, TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    rw [h0, hOp]
    conv_rhs => rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Finset.sum_singleton]
  | succ k ih =>
    rw [iteratedMulComul_succ Δ (k + 1), comul_comp_convMulRight hLR,
      ← iteratedMulComul_succ Δ (k + 1), ih, map_add, map_sum, map_sum]
    simp only [hOp]
    have h1 := Finset.Nat.sum_antidiagonal_succ' (n := k + 1)
      (f := fun ij ↦ TensorProduct.map (iteratedMulComul Δ ij.1) (iteratedMulComul Δ ij.2) ∘ₗ Δ)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := k)
      (f := fun ij ↦ TensorProduct.map (iteratedMulComul Δ ij.1) (iteratedMulComul Δ ij.2) ∘ₗ Δ)
    conv_rhs => rw [h1, h2]
    abel

private lemma support_subset_range {M : Type*} [Zero M] {f : ℕ → M} {p : ℕ}
    (h : ∀ k, p ≤ k → f k = 0) : Function.support f ⊆ (Finset.range p : Set ℕ) :=
  fun k hk ↦ Finset.mem_coe.2 <| Finset.mem_range.2 <| by
    by_contra hkp; exact hk (h k (not_lt.1 hkp))

/-- In any connected coalgebra $(H, \Delta)$ over a nonunital $K$-algebra $H$, the alternating
Eulerian summands $k \mapsto (-1)^k \Psi_k(x)$ have finite support for every $x \in H$. -/
theorem hasFiniteSupport_eulerianSummand {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ)
    (x : H) :
    Function.HasFiniteSupport (fun k : ℕ ↦ (-1 : K) ^ k • iteratedMulComul Δ k x) := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  exact (Set.finite_lt_nat p).subset fun k hk ↦ not_le.1 fun hpk ↦
    hk (by dsimp only; rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ hp hpk, smul_zero])

/-- Locally finite alternating-sum representation $e(x) = \sum_{k \ge 0} (-1)^k \Psi_k(x)$ on any
connected coalgebra $(H, \Delta)$. -/
theorem eulerianIdempotent_eq_finsum {Δ : H →ₗ[K] H ⊗[K] H} (hconn : IsConnectedCoalgebra Δ)
    (x : H) :
    eulerianIdempotent hconn x = ∑ᶠ k : ℕ, (-1 : K) ^ k • iteratedMulComul Δ k x := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  rw [eulerianIdempotent_eq_eulerianPartialSum hconn hp, eulerianPartialSum_apply,
    finsum_eq_sum_of_support_subset _ (support_subset_range fun k hpk ↦ by
      rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ hp hpk, smul_zero])]

/-- Every primitive element $x \in \mathrm{Prim}(H)$ is fixed by `eulerianIdempotent`. -/
theorem eulerianIdempotent_apply_of_mem_prim {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) {x : H} (hx : x ∈ prim Δ) :
    eulerianIdempotent hconn x = x := by
  rw [eulerianIdempotent_eq_eulerianPartialSum hconn ((primFiltration_one Δ).symm ▸ hx),
    eulerianPartialSum_one, LinearMap.id_apply]

private lemma eulerianPartialSum_succ_add_convMulLeft {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (N : ℕ) :
    eulerianPartialSum Δ (N + 1) + convMulLeft Δ (eulerianPartialSum Δ N) = LinearMap.id := by
  induction N with
  | zero => rw [eulerianPartialSum_one, eulerianPartialSum_zero, convMulLeft_zero, add_zero]
  | succ N ih =>
    have hsplit : eulerianPartialSum Δ (N + 2) + convMulLeft Δ (eulerianPartialSum Δ (N + 1)) =
        (eulerianPartialSum Δ (N + 1) + convMulLeft Δ (eulerianPartialSum Δ N)) +
          ((-1 : K) ^ (N + 1) • iteratedMulComul Δ (N + 1) +
            (-1 : K) ^ N • convMulLeft Δ (iteratedMulComul Δ N)) := by
      rw [eulerianPartialSum_succ Δ (N + 1), eulerianPartialSum_succ Δ N, convMulLeft_add,
        convMulLeft_smul]; abel
    rw [hsplit, ih, ← hΔ.iteratedMulComul_succ_eq_convMulLeft, pow_succ, mul_neg, mul_one,
      neg_smul, neg_add_cancel, add_zero]

/-- On any coassociative connected coalgebra $(H, \Delta)$ over a nonunital $K$-algebra $H$,
$e(x) + (\mathrm{id}_H \star e)(x) = x$ for all $x \in H$. -/
theorem eulerianIdempotent_add_convMulLeft {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (hconn : IsConnectedCoalgebra Δ) (x : H) :
    eulerianIdempotent hconn x + convMulLeft Δ (eulerianIdempotent hconn) x = x := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  obtain ⟨t, ht⟩ := (mem_primFiltration_succ_iff Δ p x).1
    (primFiltration_mono Δ (Nat.le_succ p) hp)
  have hconv : convMulLeft Δ (eulerianIdempotent hconn) x =
      convMulLeft Δ (eulerianPartialSum Δ p) x := by
    rw [convMulLeft_apply, convMulLeft_apply, ← ht]
    exact congr_arg (LinearMap.mul' K H)
      (TensorProduct.inductionOn t
        (fun a b ↦ by simp [eulerianIdempotent_eq_eulerianPartialSum hconn b.2])
        (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]))
  rw [eulerianIdempotent_eq_eulerianPartialSum hconn (primFiltration_mono Δ (Nat.le_succ p) hp),
    hconv]
  simpa only [LinearMap.add_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (eulerianPartialSum_succ_add_convMulLeft hΔ p) x

private lemma alternating_telescope {M : Type*} [AddCommGroup M] [Module K M] (N : ℕ) (a b : M) :
    (-1 : K) ^ N • a + (-1 : K) ^ (N + 1) • (b + a) = (-1 : K) ^ (N + 1) • b := by
  rw [pow_succ, mul_neg, mul_one, neg_smul, neg_smul, smul_add]; abel

/-- Telescoping antidiagonal formula $E_{N+1}(x \cdot y) = (-1)^N \sum_{i+j=N} \Psi_i(x) \cdot
\Psi_j(y)$ for partial Eulerian sums in a Loday–Ronco nonunital infinitesimal bialgebra. -/
theorem eulerianPartialSum_succ_mul {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (N : ℕ) (x y : H) :
    eulerianPartialSum Δ (N + 1) (x * y) =
      (-1 : K) ^ N • ∑ ij ∈ Finset.antidiagonal N,
        iteratedMulComul Δ ij.1 x * iteratedMulComul Δ ij.2 y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [eulerianPartialSum_succ, LinearMap.add_apply, LinearMap.smul_apply, ih,
      iteratedMulComul_succ_mul hLR]
    exact alternating_telescope N _ _

/-- Telescoping antidiagonal formula $\Delta \circ E_{N+1} = (-1)^N \sum_{i+j=N} (\Psi_i \otimes
\Psi_j) \circ \Delta$ in a Loday–Ronco nonunital infinitesimal bialgebra. -/
theorem comul_comp_eulerianPartialSum_succ {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (N : ℕ) :
    Δ ∘ₗ eulerianPartialSum Δ (N + 1) =
      (-1 : K) ^ N • ∑ ij ∈ Finset.antidiagonal N,
        TensorProduct.map (iteratedMulComul Δ ij.1) (iteratedMulComul Δ ij.2) ∘ₗ Δ := by
  induction N with
  | zero =>
    rw [eulerianPartialSum_one, LinearMap.comp_id, pow_zero, one_smul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, iteratedMulComul_zero,
      TensorProduct.map_id, LinearMap.id_comp]
  | succ N ih =>
    rw [eulerianPartialSum_succ, LinearMap.comp_add, LinearMap.comp_smul, ih,
      comul_comp_iteratedMulComul_succ hLR]
    exact alternating_telescope N _ _

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $e(x \cdot y) = 0$. -/
theorem eulerianIdempotent_mul_eq_zero {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) (x y : H) :
    eulerianIdempotent hconn (x * y) = 0 := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  obtain ⟨q, hq⟩ := (isConnectedCoalgebra_iff Δ).1 hconn y
  have hxy : x * y ∈ primFiltration Δ (p + q + 1) :=
    primFiltration_mono Δ (Nat.le_succ (p + q)) (hLR.mul_mem_primFiltration hp hq)
  rw [eulerianIdempotent_eq_eulerianPartialSum hconn hxy, eulerianPartialSum_succ_mul hLR]
  suffices hsum : (∑ ij ∈ Finset.antidiagonal (p + q),
      iteratedMulComul Δ ij.1 x * iteratedMulComul Δ ij.2 y) = 0 by rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rcases le_or_gt p ij.1 with hpi | hpi
  · rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ hp hpi, zero_mul]
  · rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ hq (by omega), mul_zero]

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $\Delta(e(x)) = 0$. -/
theorem comul_eulerianIdempotent_eq_zero {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) (x : H) :
    Δ (eulerianIdempotent hconn x) = 0 := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  obtain ⟨t, ht⟩ := (mem_primFiltration_succ_iff Δ p x).1
    (primFiltration_mono Δ (Nat.le_succ p) hp)
  have hp2 : x ∈ primFiltration Δ (2 * p + 1) := primFiltration_mono Δ (by omega) hp
  rw [eulerianIdempotent_eq_eulerianPartialSum hconn hp2, ← LinearMap.comp_apply,
    comul_comp_eulerianPartialSum_succ hLR]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, ← ht]
  suffices hsum : (∑ ij ∈ Finset.antidiagonal (2 * p),
      TensorProduct.map (iteratedMulComul Δ ij.1) (iteratedMulComul Δ ij.2)
        (TensorProduct.map (primFiltration Δ p).subtype (primFiltration Δ p).subtype t)) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  refine TensorProduct.inductionOn t (fun a b ↦ ?_)
    (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
  simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
  rcases le_or_gt p ij.1 with hpi | hpi
  · rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ a.2 hpi, TensorProduct.zero_tmul]
  · rw [iteratedMulComul_eq_zero_of_mem_primFiltration Δ b.2 (by omega), TensorProduct.tmul_zero]

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $e(x) \in \mathrm{Prim}(H)$. -/
theorem eulerianIdempotent_mem_prim {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) (x : H) :
    eulerianIdempotent hconn x ∈ prim Δ :=
  (mem_prim_iff Δ _).2 (comul_eulerianIdempotent_eq_zero hLR hconn x)

/-- Corestriction $e_{\mathrm{Prim}} : H \to_K \mathrm{Prim}(H)$ of `eulerianIdempotent` onto the
primitive submodule in a connected Loday–Ronco nonunital infinitesimal bialgebra. -/
noncomputable def eulerianIdempotentPrim {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    H →ₗ[K] prim Δ :=
  (eulerianIdempotent hconn).codRestrict (prim Δ) (eulerianIdempotent_mem_prim hLR hconn)

/-- Definitional `LinearMap.codRestrict` construction of
`InfinitesimalBialgebra.eulerianIdempotentPrim`. -/
theorem eulerianIdempotentPrim_def {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    eulerianIdempotentPrim hLR hconn =
      (eulerianIdempotent hconn).codRestrict (prim Δ) (eulerianIdempotent_mem_prim hLR hconn) := rfl

/-- Coercing `eulerianIdempotentPrim hLR hconn x` back to `H` yields
`eulerianIdempotent hconn x`. -/
@[simp, grind =] theorem coe_eulerianIdempotentPrim {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) (x : H) :
    (eulerianIdempotentPrim hLR hconn x : H) = eulerianIdempotent hconn x := rfl

/-- Composing the primitive inclusion `(prim Δ).subtype` with `eulerianIdempotentPrim hLR hconn`
recovers `eulerianIdempotent hconn`. -/
@[simp, grind =] theorem subtype_comp_eulerianIdempotentPrim {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    (prim Δ).subtype ∘ₗ eulerianIdempotentPrim hLR hconn = eulerianIdempotent hconn :=
  LinearMap.ext fun _ ↦ rfl

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $\mathrm{im}(e) =
\mathrm{Prim}(H)$. -/
theorem range_eulerianIdempotent {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    LinearMap.range (eulerianIdempotent hconn) = prim Δ := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ eulerianIdempotent_mem_prim hLR hconn x,
    fun hy ↦ ⟨y, eulerianIdempotent_apply_of_mem_prim hconn hy⟩⟩

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $e \circ e = e$. -/
theorem eulerianIdempotent_comp_self {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    (eulerianIdempotent hconn).comp (eulerianIdempotent hconn) = eulerianIdempotent hconn :=
  LinearMap.ext fun x ↦ eulerianIdempotent_apply_of_mem_prim hconn
    (eulerianIdempotent_mem_prim hLR hconn x)

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $e$ is idempotent in
$\mathrm{End}_K(H)$. -/
theorem isIdempotentElem_eulerianIdempotent {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    IsIdempotentElem (eulerianIdempotent hconn) := eulerianIdempotent_comp_self hLR hconn

/-- `eulerianIdempotentPrim` is a $K$-linear retraction of $\mathrm{Prim}(H) \hookrightarrow H$. -/
@[simp, grind =] theorem eulerianIdempotentPrim_comp_subtype {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    (eulerianIdempotentPrim hLR hconn).comp (prim Δ).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (eulerianIdempotent_apply_of_mem_prim hconn x.2)

/-- For any $x \in F_p H$ and $k \ge p$, the convolution power $e^{\star (k+1)}(x)$ vanishes. -/
theorem eulerianConvPow_eq_zero_of_mem_primFiltration {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) {p k : ℕ} {x : H}
    (hx : x ∈ primFiltration Δ p) (hpk : p ≤ k) : eulerianConvPow hconn k x = 0 := by
  rw [eulerianConvPow_apply, iteratedComul_eq_zero_of_mem_primFiltration Δ hx hpk, map_zero,
    map_zero]

/-- On any connected coalgebra $(H, \Delta)$ over a nonunital $K$-algebra $H$, the convolution
powers $k \mapsto e^{\star (k+1)}(x)$ have finite support for every $x \in H$. -/
theorem hasFiniteSupport_eulerianConvPow_apply {Δ : H →ₗ[K] H ⊗[K] H}
    (hconn : IsConnectedCoalgebra Δ) (x : H) :
    Function.HasFiniteSupport (fun k : ℕ ↦ eulerianConvPow hconn k x) := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  exact (Set.finite_lt_nat p).subset fun k hk ↦ not_le.1 fun hpk ↦
    hk (eulerianConvPow_eq_zero_of_mem_primFiltration hconn hp hpk)

private lemma id_eq_sum_eulerianConvPow_add_convMulLeft {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (hconn : IsConnectedCoalgebra Δ) (m : ℕ) :
    (LinearMap.id : H →ₗ[K] H) =
      (∑ k ∈ Finset.range (m + 1), eulerianConvPow hconn k) +
        convMulLeft Δ (eulerianConvPow hconn m) := by
  have hid : (LinearMap.id : H →ₗ[K] H) =
      eulerianIdempotent hconn + convMul Δ LinearMap.id (eulerianIdempotent hconn) :=
    LinearMap.ext fun x ↦ by
      rw [LinearMap.id_apply, LinearMap.add_apply, convMul_id_left,
        eulerianIdempotent_add_convMulLeft hΔ hconn]
  induction m with
  | zero => rw [Finset.sum_range_one, eulerianConvPow_zero, ← convMul_id_left]; exact hid
  | succ m ih =>
    have hstep : convMulLeft Δ (eulerianConvPow hconn m) =
        eulerianConvPow hconn (m + 1) + convMulLeft Δ (eulerianConvPow hconn (m + 1)) := by
      rw [← convMul_id_left]
      conv_lhs => rw [hid]
      rw [convMul_add_left, hΔ.convMul_assoc, ← eulerianConvPow_succ_eq_convMulLeft hΔ hconn m,
        convMul_id_left]
    rw [Finset.sum_range_succ, add_assoc, ← hstep]; exact ih

/-- On any coassociative connected coalgebra $(H, \Delta)$ over a nonunital $K$-algebra $H$, every
$x \in F_p H$ decomposes as $x = \sum_{k=0}^{p-1} e^{\star (k+1)}(x)$. -/
theorem eq_sum_eulerianConvPow_of_mem_primFiltration {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (hconn : IsConnectedCoalgebra Δ) {p : ℕ} {x : H}
    (hx : x ∈ primFiltration Δ p) : x = ∑ k ∈ Finset.range p, eulerianConvPow hconn k x := by
  rcases p with _ | m
  · rw [primFiltration_zero, Submodule.mem_bot] at hx; subst hx; simp
  · obtain ⟨t, ht⟩ := (mem_primFiltration_succ_iff Δ m x).1 hx
    have hrem : convMulLeft Δ (eulerianConvPow hconn m) x = 0 := by
      rw [convMulLeft_apply, ← ht]
      exact TensorProduct.inductionOn t
        (fun a b ↦ by simp [eulerianConvPow_eq_zero_of_mem_primFiltration hconn b.2 le_rfl])
        (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv, add_zero])
    simpa [LinearMap.sum_apply, hrem] using
      LinearMap.congr_fun (id_eq_sum_eulerianConvPow_add_convMulLeft hΔ hconn m) x

/-- Locally finite convolution-power decomposition $x = \sum_{k \ge 0} e^{\star (k+1)}(x)$ on any
coassociative connected coalgebra $(H, \Delta)$ over a nonunital $K$-algebra $H$. -/
theorem eq_finsum_eulerianConvPow {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (hconn : IsConnectedCoalgebra Δ) (x : H) :
    x = ∑ᶠ k : ℕ, eulerianConvPow hconn k x := by
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  rw [finsum_eq_sum_of_support_subset _ (support_subset_range fun _ hpk ↦
      eulerianConvPow_eq_zero_of_mem_primFiltration hconn hp hpk)]
  exact eq_sum_eulerianConvPow_of_mem_primFiltration hΔ hconn hp

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $e^{\star (k+1)}(x) \in
\mathrm{Prim}(H)^{\cdot (k+1)}$ for all $k \in \mathbb{N}$ and $x \in H$. -/
theorem eulerianConvPow_mem_primPow {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) (k : ℕ) (x : H) :
    eulerianConvPow hconn k x ∈ primPow Δ k := by
  induction k generalizing x with
  | zero => rw [eulerianConvPow_zero, primPow_zero]; exact eulerianIdempotent_mem_prim hLR hconn x
  | succ k ih =>
    rw [eulerianConvPow_succ, convMul_apply, primPow_succ]
    exact TensorProduct.inductionOn (Δ x)
      (fun a b ↦ Submodule.apply_mem_map₂ (LinearMap.mul K H) (ih a)
        (eulerianIdempotent_mem_prim hLR hconn b))
      (fun _ _ hu hv ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ hu hv)

private lemma primPow_le_primFiltration {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (k : ℕ) :
    primPow Δ k ≤ primFiltration Δ (k + 1) := by
  induction k with
  | zero => rw [primPow_zero, primFiltration_one]
  | succ k ih =>
    exact (primPow_succ Δ k).trans_le <| Submodule.map₂_le.2 fun _ hu _ hv ↦
      hLR.mul_mem_primFiltration (ih hu) ((primFiltration_one Δ).symm ▸ hv)

/-- In any connected Loday–Ronco nonunital infinitesimal bialgebra, $F_p H = \sum_{k=0}^{p-1}
\mathrm{Prim}(H)^{\cdot (k+1)}$ for every $p \in \mathbb{N}$. -/
theorem primFiltration_eq_biSup_primPow {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) (p : ℕ) :
    primFiltration Δ p = ⨆ k ∈ Finset.range p, primPow Δ k := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun k hk ↦ ?_)
  · rw [eq_sum_eulerianConvPow_of_mem_primFiltration hLR.isCoassociativeComul hconn hx]
    exact Submodule.sum_mem _ fun k hk ↦
      le_biSup (primPow Δ) hk (eulerianConvPow_mem_primPow hLR hconn k x)
  · exact (primPow_le_primFiltration hLR k).trans (primFiltration_mono Δ (Finset.mem_range.1 hk))

/-- Every connected Loday–Ronco nonunital infinitesimal bialgebra $H$ is generated as a $K$-module
by its iterated primitive-power submodules: $H = \sum_{k \ge 0} \mathrm{Prim}(H)^{\cdot (k+1)}$. -/
theorem iSup_primPow_eq_top {Δ : H →ₗ[K] H ⊗[K] H}
    (hLR : IsNonUnitalInfinitesimalBialgebra Δ) (hconn : IsConnectedCoalgebra Δ) :
    (⨆ k : ℕ, primPow Δ k) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨p, hp⟩ := (isConnectedCoalgebra_iff Δ).1 hconn x
  rw [eq_sum_eulerianConvPow_of_mem_primFiltration hLR.isCoassociativeComul hconn hp]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.mem_iSup_of_mem k (eulerianConvPow_mem_primPow hLR hconn k x)
end Rigidity

section PNatDeconcat
/-- Positive-integer additive semigroup algebra $R[\mathbb{N}_+]$ over a commutative ring $R$,
represented by finitely supported coefficient functions `ℕ →₀ R` with basis elements
$b_k = t^{k+1}$ ($k \in \mathbb{N}$) multiplying by $b_i \cdot b_j = b_{i+j+1}$. -/
@[ext]
structure PNatDeconcat (R : Type*) [CommRing R] where
  /-- Finitely supported coefficient function in the basis $(b_k)_{k \in \mathbb{N}}$. -/
  toFinsupp : ℕ →₀ R

/-- Bilinear multiplication on `ℕ →₀ R` sending $(\mathrm{single}\ i\ a, \mathrm{single}\ j\ b)$ to
$\mathrm{single}\ (i + j + 1)\ (a b)$. -/
noncomputable def pnatMulFinsupp (R : Type*) [CommRing R] :
    (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.lsum R fun i ↦
    (LinearMap.lsmul R ((ℕ →₀ R) →ₗ[R] (ℕ →₀ R))).flip (Finsupp.lmapDomain R R fun j ↦ i + j + 1)

/-- Definitional `Finsupp.lsum` formula for `InfinitesimalBialgebra.pnatMulFinsupp`. -/
theorem pnatMulFinsupp_def (R : Type*) [CommRing R] :
    pnatMulFinsupp R = Finsupp.lsum R fun i ↦
      (LinearMap.lsmul R ((ℕ →₀ R) →ₗ[R] (ℕ →₀ R))).flip
        (Finsupp.lmapDomain R R fun j ↦ i + j + 1) := rfl

/-- Multiplying single-supported elements under `pnatMulFinsupp R` shifts indices by
`i + j + 1` and multiplies coefficients. -/
@[simp, grind =] theorem pnatMulFinsupp_single (R : Type*) [CommRing R] (i j : ℕ) (a b : R) :
    pnatMulFinsupp R (Finsupp.single i a) (Finsupp.single j b) =
      Finsupp.single (i + j + 1) (a * b) := by simp [pnatMulFinsupp_def, smul_eq_mul]

private lemma pnatMulFinsupp_assoc (R : Type*) [CommRing R] (x y z : ℕ →₀ R) :
    pnatMulFinsupp R (pnatMulFinsupp R x y) z = pnatMulFinsupp R x (pnatMulFinsupp R y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp [map_add, LinearMap.add_apply, hx₁, hx₂]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hy₁ hy₂ => simp [map_add, LinearMap.add_apply, hy₁, hy₂]
    | single j b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add _ _ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂]
      | single k c => simp only [pnatMulFinsupp_single, mul_assoc]; congr 1; omega

/-- Associative nonunital ring structure on `PNatDeconcat R` with $b_i \cdot b_j = b_{i+j+1}$. -/
noncomputable instance instNonUnitalRingPNatDeconcat (R : Type*) [CommRing R] :
    NonUnitalRing (PNatDeconcat R) where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩; mul x y := ⟨pnatMulFinsupp R x.toFinsupp y.toFinsupp⟩
  add_assoc _ _ _ := PNatDeconcat.ext (add_assoc _ _ _)
  zero_add _ := PNatDeconcat.ext (zero_add _); add_zero _ := PNatDeconcat.ext (add_zero _)
  add_comm _ _ := PNatDeconcat.ext (add_comm _ _); nsmul_zero _ := PNatDeconcat.ext (zero_smul _ _)
  nsmul_succ n x := PNatDeconcat.ext (succ_nsmul x.1 n)
  zsmul_zero' _ := PNatDeconcat.ext (zero_smul _ _)
  zsmul_succ' n x := PNatDeconcat.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := PNatDeconcat.ext (SubNegMonoid.zsmul_neg' n x.1)
  sub_eq_add_neg _ _ := PNatDeconcat.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := PNatDeconcat.ext (neg_add_cancel _)
  left_distrib x _ _ := PNatDeconcat.ext (map_add (pnatMulFinsupp R x.1) _ _)
  right_distrib x y z := PNatDeconcat.ext (by
    change pnatMulFinsupp R (x.1 + y.1) z.1 = pnatMulFinsupp R x.1 z.1 + pnatMulFinsupp R y.1 z.1
    rw [map_add, LinearMap.add_apply])
  zero_mul y := PNatDeconcat.ext (by
    change pnatMulFinsupp R 0 y.1 = 0; rw [map_zero, LinearMap.zero_apply])
  mul_zero x := PNatDeconcat.ext (map_zero (pnatMulFinsupp R x.1))
  mul_assoc x y z := by exact PNatDeconcat.ext (pnatMulFinsupp_assoc R x.1 y.1 z.1)

/-- $R$-module structure on `InfinitesimalBialgebra.PNatDeconcat`. -/
noncomputable instance instModulePNatDeconcat (R : Type*) [CommRing R] :
    Module R (PNatDeconcat R) where
  smul r x := ⟨r • x.toFinsupp⟩; one_smul x := PNatDeconcat.ext (one_smul R x.toFinsupp)
  mul_smul r s x := PNatDeconcat.ext (mul_smul r s x.1)
  smul_zero r := PNatDeconcat.ext (smul_zero r); zero_smul x := PNatDeconcat.ext (zero_smul R x.1)
  smul_add r x y := PNatDeconcat.ext (smul_add r x.1 y.1)
  add_smul r s x := PNatDeconcat.ext (add_smul r s x.1)

/-- Left scalar-tower compatibility `(r • x) * y = r • (x * y)` on `PNatDeconcat R`. -/
noncomputable instance instIsScalarTowerPNatDeconcat (R : Type*) [CommRing R] :
    IsScalarTower R (PNatDeconcat R) (PNatDeconcat R) where
  smul_assoc r x y := PNatDeconcat.ext (by
    change pnatMulFinsupp R (r • x.1) y.1 = r • pnatMulFinsupp R x.1 y.1
    rw [map_smul, LinearMap.smul_apply])

/-- Right scalar-multiplication compatibility `r • (x * y) = x * (r • y)` on `PNatDeconcat R`. -/
noncomputable instance instSMulCommClassPNatDeconcat (R : Type*) [CommRing R] :
    SMulCommClass R (PNatDeconcat R) (PNatDeconcat R) where
  smul_comm r x y := PNatDeconcat.ext (by
    change r • pnatMulFinsupp R x.1 y.1 = pnatMulFinsupp R x.1 (r • y.1); rw [map_smul])

section PNatBasic
variable {R : Type*} [CommRing R]
/-- The underlying finitely supported function of `0 : PNatDeconcat R` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero : (0 : PNatDeconcat R).toFinsupp = 0 := rfl

/-- Addition in `PNatDeconcat R` acts pointwise on `toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_add (x y : PNatDeconcat R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Negation in `PNatDeconcat R` acts pointwise on `toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_neg (x : PNatDeconcat R) : (-x).toFinsupp = -x.toFinsupp := rfl

/-- Subtraction in `PNatDeconcat R` acts pointwise on `toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_sub (x y : PNatDeconcat R) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- Scalar multiplication in `PNatDeconcat R` acts pointwise on `toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_smul (r : R) (x : PNatDeconcat R) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

variable (R) in
/-- $R$-linear equivalence identifying `InfinitesimalBialgebra.PNatDeconcat` with `ℕ →₀ R`. -/
noncomputable def toFinsuppLinearEquiv : PNatDeconcat R ≃ₗ[R] (ℕ →₀ R) where
  toFun := PNatDeconcat.toFinsupp; invFun := PNatDeconcat.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Applying `toFinsuppLinearEquiv R` to `x` returns `x.toFinsupp`. -/
@[simp, grind =] theorem toFinsuppLinearEquiv_apply (x : PNatDeconcat R) :
    toFinsuppLinearEquiv R x = x.toFinsupp := rfl

/-- Applying `(toFinsuppLinearEquiv R).symm` to `f` returns `⟨f⟩`. -/
@[simp, grind =] theorem toFinsuppLinearEquiv_symm_apply (f : ℕ →₀ R) :
    (toFinsuppLinearEquiv R).symm f = ⟨f⟩ := rfl

variable (R) in
/-- The $k$-th standard basis element $b_k = t^{k+1}$ of `InfinitesimalBialgebra.PNatDeconcat`. -/
noncomputable def basisElem (k : ℕ) : PNatDeconcat R := ⟨Finsupp.single k 1⟩

/-- Definitional formula `⟨Finsupp.single k 1⟩` for
`InfinitesimalBialgebra.basisElem R k`. -/
theorem basisElem_def (k : ℕ) : basisElem R k = ⟨Finsupp.single k 1⟩ := rfl

/-- The underlying finitely supported function of `basisElem R k` is `Finsupp.single k 1`. -/
@[simp, grind =] theorem toFinsupp_basisElem (k : ℕ) :
    (basisElem R k).toFinsupp = Finsupp.single k 1 := rfl

/-- Multiplying basis elements `basisElem R i` and `basisElem R j` yields
`basisElem R (i + j + 1)`. -/
@[simp, grind =] theorem basisElem_mul_basisElem (i j : ℕ) :
    basisElem R i * basisElem R j = basisElem R (i + j + 1) :=
  PNatDeconcat.ext (by
    change pnatMulFinsupp R (Finsupp.single i 1) (Finsupp.single j 1) = Finsupp.single (i + j + 1) 1
    rw [pnatMulFinsupp_single, mul_one])

private lemma eq_sum_smul_basisElem (x : PNatDeconcat R) :
    x = ∑ k ∈ x.toFinsupp.support, x.toFinsupp k • basisElem R k := by
  apply PNatDeconcat.ext
  have hmap := map_sum (toFinsuppLinearEquiv R)
    (fun k ↦ x.toFinsupp k • basisElem R k) x.toFinsupp.support
  simp only [toFinsuppLinearEquiv_apply, toFinsupp_smul, toFinsupp_basisElem,
    Finsupp.smul_single', mul_one] at hmap
  exact (Finsupp.sum_single x.toFinsupp).symm.trans hmap.symm

/-- Two $R$-linear maps out of `PNatDeconcat R` agree if they agree on all `basisElem R k`. -/
theorem PNatDeconcat.lhom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : PNatDeconcat R →ₗ[R] M}
    (h : ∀ k : ℕ, f (basisElem R k) = g (basisElem R k)) : f = g := by
  ext x; rw [eq_sum_smul_basisElem x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, h k]

variable (R) in
/-- Reduced deconcatenation coproduct $\Delta_{\mathrm{dec}} : R[\mathbb{N}_+] \to_R
R[\mathbb{N}_+] \otimes_R R[\mathbb{N}_+]$ sending $b_0 \mapsto 0$ and
$b_{m+1} \mapsto \sum_{i+j=m} b_i \otimes_R b_j$. -/
noncomputable def deconcatComul : PNatDeconcat R →ₗ[R] PNatDeconcat R ⊗[R] PNatDeconcat R :=
  Finsupp.lsum R (fun (k : ℕ) ↦ match k with
    | 0 => 0
    | m + 1 => (LinearMap.lsmul R _).flip
        (∑ ij ∈ Finset.antidiagonal m, basisElem R ij.1 ⊗ₜ[R] basisElem R ij.2)) ∘ₗ
    (toFinsuppLinearEquiv R).toLinearMap

/-- Definitional `Finsupp.lsum` formula for `InfinitesimalBialgebra.deconcatComul`. -/
theorem deconcatComul_def : deconcatComul R =
    Finsupp.lsum R (fun (k : ℕ) ↦ match k with
      | 0 => 0
      | m + 1 => (LinearMap.lsmul R _).flip
          (∑ ij ∈ Finset.antidiagonal m, basisElem R ij.1 ⊗ₜ[R] basisElem R ij.2)) ∘ₗ
      (toFinsuppLinearEquiv R).toLinearMap := rfl

/-- Reduced deconcatenation sends the initial basis element `basisElem R 0` to `0`. -/
@[simp, grind =] theorem deconcatComul_basisElem_zero :
    deconcatComul R (basisElem R 0) = 0 := by simp [deconcatComul_def]

/-- Reduced deconcatenation sends `basisElem R (m + 1)` to
`∑ ij ∈ Finset.antidiagonal m, basisElem R ij.1 ⊗ₜ[R] basisElem R ij.2`. -/
@[simp, grind =] theorem deconcatComul_basisElem_succ (m : ℕ) :
    deconcatComul R (basisElem R (m + 1)) =
      ∑ ij ∈ Finset.antidiagonal m, basisElem R ij.1 ⊗ₜ[R] basisElem R ij.2 := by
  simp [deconcatComul_def]

local notation "P" => PNatDeconcat R
private lemma deconcatComul_mul_basisElem_zero (y : P) :
    deconcatComul R (basisElem R 0 * y) =
      (LinearMap.mulLeft R (basisElem R 0)).rTensor P (deconcatComul R y) +
        basisElem R 0 ⊗ₜ[R] y := by
  refine LinearMap.congr_fun (PNatDeconcat.lhom_ext fun n ↦ ?_ :
    deconcatComul R ∘ₗ LinearMap.mulLeft R (basisElem R 0) =
      (LinearMap.mulLeft R (basisElem R 0)).rTensor P ∘ₗ deconcatComul R +
        TensorProduct.mk R P P (basisElem R 0)) y
  rcases n with _ | m
  · simp
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      basisElem_mul_basisElem, zero_add, deconcatComul_basisElem_succ, map_sum,
      LinearMap.rTensor_tmul, TensorProduct.mk_apply]
    rw [Finset.Nat.sum_antidiagonal_succ]; abel

/-- The reduced deconcatenation coproduct `deconcatComul R` is coassociative. -/
theorem isCoassociativeComul_deconcatComul : IsCoassociativeComul (deconcatComul R) := by
  have hcomm : (TensorProduct.assoc R P P P).toLinearMap ∘ₗ
      ((LinearMap.mulLeft R (basisElem R 0)).rTensor P).rTensor P =
        (LinearMap.mulLeft R (basisElem R 0)).rTensor (P ⊗[R] P) ∘ₗ
          (TensorProduct.assoc R P P P).toLinearMap := TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  have hL : (TensorProduct.assoc R P P P).toLinearMap ∘ₗ (deconcatComul R).rTensor P ∘ₗ
      (LinearMap.mulLeft R (basisElem R 0)).rTensor P =
        (LinearMap.mulLeft R (basisElem R 0)).rTensor (P ⊗[R] P) ∘ₗ
          (TensorProduct.assoc R P P P).toLinearMap ∘ₗ (deconcatComul R).rTensor P +
          TensorProduct.mk R P (P ⊗[R] P) (basisElem R 0) := by
    refine TensorProduct.ext' fun u v ↦ ?_
    have huv := LinearMap.congr_fun hcomm ((deconcatComul R u) ⊗ₜ[R] v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul] at huv
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.mulLeft_apply, deconcatComul_mul_basisElem_zero, TensorProduct.add_tmul, map_add,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.mk_apply, huv]
  have hR : (deconcatComul R).lTensor P ∘ₗ (LinearMap.mulLeft R (basisElem R 0)).rTensor P =
      (LinearMap.mulLeft R (basisElem R 0)).rTensor (P ⊗[R] P) ∘ₗ (deconcatComul R).lTensor P :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [isCoassociativeComul_iff]
  refine PNatDeconcat.lhom_ext fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have hbk : basisElem R (k + 1) = basisElem R 0 * basisElem R k := by simp [zero_add]
    have h1 := LinearMap.congr_fun hL (deconcatComul R (basisElem R k))
    have h2 := LinearMap.congr_fun hR (deconcatComul R (basisElem R k))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
      TensorProduct.mk_apply] at ih h1 h2 ⊢
    rw [hbk, deconcatComul_mul_basisElem_zero, map_add, map_add, map_add, LinearMap.rTensor_tmul,
      deconcatComul_basisElem_zero, TensorProduct.zero_tmul, map_zero, add_zero,
      LinearMap.lTensor_tmul, h1, h2, ih]

private lemma deconcatComul_basisElem_mul (a : ℕ) (y : P) :
    deconcatComul R (basisElem R a * y) =
      (LinearMap.mulLeft R (basisElem R a)).rTensor P (deconcatComul R y) +
        (LinearMap.mulRight R y).lTensor P (deconcatComul R (basisElem R a)) +
        basisElem R a ⊗ₜ[R] y := by
  induction a with
  | zero => rw [deconcatComul_mul_basisElem_zero, deconcatComul_basisElem_zero, map_zero, add_zero]
  | succ a ih =>
    have hba : basisElem R (a + 1) = basisElem R 0 * basisElem R a := by simp [zero_add]
    have hLmul : (LinearMap.mulLeft R (basisElem R 0)).rTensor P ∘ₗ
        (LinearMap.mulLeft R (basisElem R a)).rTensor P =
          (LinearMap.mulLeft R (basisElem R (a + 1))).rTensor P := by
      rw [← LinearMap.rTensor_comp]; congr 1; ext z
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, hba, mul_assoc]
    have hcomm : (LinearMap.mulLeft R (basisElem R 0)).rTensor P ∘ₗ
        (LinearMap.mulRight R y).lTensor P = (LinearMap.mulRight R y).lTensor P ∘ₗ
          (LinearMap.mulLeft R (basisElem R 0)).rTensor P := TensorProduct.ext' fun _ _ ↦ rfl
    have hLapply := LinearMap.congr_fun hLmul (deconcatComul R y)
    have hCapply := LinearMap.congr_fun hcomm (deconcatComul R (basisElem R a))
    simp only [LinearMap.comp_apply] at hLapply hCapply
    calc
      deconcatComul R (basisElem R (a + 1) * y)
        = (LinearMap.mulLeft R (basisElem R 0)).rTensor P (deconcatComul R (basisElem R a * y)) +
            basisElem R 0 ⊗ₜ[R] (basisElem R a * y) := by
          rw [hba, mul_assoc, deconcatComul_mul_basisElem_zero]
      _ = (LinearMap.mulLeft R (basisElem R (a + 1))).rTensor P (deconcatComul R y) +
            (LinearMap.mulRight R y).lTensor P
              ((LinearMap.mulLeft R (basisElem R 0)).rTensor P (deconcatComul R (basisElem R a)) +
                basisElem R 0 ⊗ₜ[R] basisElem R a) + basisElem R (a + 1) ⊗ₜ[R] y := by
          rw [ih, map_add, map_add, hLapply, hCapply, map_add, LinearMap.lTensor_tmul,
            LinearMap.mulRight_apply, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← hba]; abel
      _ = (LinearMap.mulLeft R (basisElem R (a + 1))).rTensor P (deconcatComul R y) +
            (LinearMap.mulRight R y).lTensor P (deconcatComul R (basisElem R (a + 1))) +
            basisElem R (a + 1) ⊗ₜ[R] y := by rw [← deconcatComul_mul_basisElem_zero, ← hba]

/-- Equipped with `InfinitesimalBialgebra.deconcatComul`, `InfinitesimalBialgebra.PNatDeconcat` is
a Loday–Ronco nonunital infinitesimal bialgebra over $R$. -/
theorem isNonUnitalInfinitesimalBialgebra_deconcatComul :
    IsNonUnitalInfinitesimalBialgebra (deconcatComul R) := by
  refine (isNonUnitalInfinitesimalBialgebra_iff (deconcatComul R)).2
    ⟨isCoassociativeComul_deconcatComul, fun x y ↦ ?_⟩
  let mulFlipTensor : P →ₗ[R] P ⊗[R] P →ₗ[R] P ⊗[R] P :=
    { toFun z := (LinearMap.mulLeft R z).rTensor P
      map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [add_mul, TensorProduct.add_tmul]
      map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by
        simp [smul_mul_assoc, TensorProduct.smul_tmul'] }
  exact LinearMap.congr_fun (PNatDeconcat.lhom_ext fun a ↦ deconcatComul_basisElem_mul a y :
    deconcatComul R ∘ₗ LinearMap.mulRight R y =
      mulFlipTensor.flip (deconcatComul R y) +
        (LinearMap.mulRight R y).lTensor P ∘ₗ deconcatComul R +
        (TensorProduct.mk R P P).flip y) x

/-- The initial basis element $b_0 \in R[\mathbb{N}_+]$ is primitive under `deconcatComul R`. -/
theorem basisElem_zero_mem_prim : basisElem R 0 ∈ prim (deconcatComul R) :=
  (mem_prim_iff (deconcatComul R) _).2 deconcatComul_basisElem_zero

/-- For every $k \in \mathbb{N}$, $b_k \in F_{k+1}(R[\mathbb{N}_+])$. -/
theorem basisElem_mem_primFiltration (k : ℕ) :
    basisElem R k ∈ primFiltration (deconcatComul R) (k + 1) := by
  induction k with
  | zero => rw [primFiltration_one]; exact basisElem_zero_mem_prim
  | succ k ih =>
    have hbk : basisElem R (k + 1) = basisElem R 0 * basisElem R k := by simp [zero_add]
    have hb0 : basisElem R 0 ∈ primFiltration (deconcatComul R) 1 :=
      (primFiltration_one (deconcatComul R)).symm ▸ basisElem_zero_mem_prim
    have hmul := isNonUnitalInfinitesimalBialgebra_deconcatComul.mul_mem_primFiltration hb0 ih
    rwa [← hbk, Nat.add_comm 1 (k + 1)] at hmul

/-- Equipped with `deconcatComul R`, `PNatDeconcat R` is a connected coalgebra over $R$. -/
theorem isConnectedCoalgebra_deconcatComul : IsConnectedCoalgebra (deconcatComul R) := by
  rw [isConnectedCoalgebra_iff]
  intro x
  let p := x.toFinsupp.support.sup fun k ↦ k + 1
  have hmem : (∑ k ∈ x.toFinsupp.support, x.toFinsupp k • basisElem R k) ∈
      primFiltration (deconcatComul R) p :=
    Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (primFiltration_mono (deconcatComul R) (Finset.le_sup (f := fun j ↦ j + 1) hk)
        (basisElem_mem_primFiltration k))
  exact ⟨p, eq_sum_smul_basisElem x ▸ hmem⟩
end PNatBasic

section PNatNontrivial
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring $R$, every basis element $b_k \in R[\mathbb{N}_+]$ is
nonzero. -/
theorem basisElem_ne_zero (k : ℕ) : basisElem R k ≠ 0 := fun h ↦ by
  simpa using congr_arg (fun x : PNatDeconcat R ↦ x.toFinsupp k) h

/-- Over any nontrivial commutative ring $R$, `deconcatComul R` is nonzero. -/
theorem deconcatComul_ne_zero : deconcatComul R ≠ 0 := fun h ↦ by
  let coeffZero : PNatDeconcat R →ₗ[R] R :=
    Finsupp.lapply (0 : ℕ) ∘ₗ (toFinsuppLinearEquiv R).toLinearMap
  have h1 := congr_arg ((TensorProduct.lid R R).toLinearMap ∘ₗ
      TensorProduct.map coeffZero coeffZero) (LinearMap.congr_fun h (basisElem R 1))
  simp [coeffZero] at h1

/-- Over any nontrivial commutative ring $R$, $R[\mathbb{N}_+]$ with reduced deconcatenation is a
nontrivial connected Loday–Ronco nonunital infinitesimal bialgebra possessing a nonzero primitive
element. -/
theorem exists_nontrivial_connected_nonUnitalInfinitesimalBialgebra :
    ∃ (_ : Nontrivial (PNatDeconcat R))
      (Δ : PNatDeconcat R →ₗ[R] PNatDeconcat R ⊗[R] PNatDeconcat R)
      (_ : Δ ≠ 0) (_ : IsNonUnitalInfinitesimalBialgebra Δ) (_ : IsConnectedCoalgebra Δ)
      (x : PNatDeconcat R), x ∈ prim Δ ∧ x ≠ 0 :=
  ⟨⟨⟨basisElem R 0, 0, basisElem_ne_zero R 0⟩⟩, deconcatComul R, deconcatComul_ne_zero R,
    isNonUnitalInfinitesimalBialgebra_deconcatComul, isConnectedCoalgebra_deconcatComul,
    basisElem R 0, basisElem_zero_mem_prim, basisElem_ne_zero R 0⟩
end PNatNontrivial
end PNatDeconcat
end InfinitesimalBialgebra
