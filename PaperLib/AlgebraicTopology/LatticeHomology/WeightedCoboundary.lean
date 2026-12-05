module

public import PaperLib.AlgebraicTopology.LatticeHomology.CubicalChain

import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Cubical $\mathcal{T}_0^+$-Valuations and Némethi's Weighted Coboundary Complex

This module develops cubical $\mathcal{T}_0^+$-valuations $\tau_w(c) = [U^{-w(c)}] \in
\mathcal{T}_0^+$, $\mathbb{Z}$-linear cubical weight evaluation cochains $\mathrm{ev}_w^q$,
plumbing cubical valuations $\tau_{I, k}$, weight-shift and face-transition laws along
`faceDropBack` and `faceDropFront`, Némethi's $\mathbb{Z}[U]$-linear weighted
cubical coboundary $\delta_w^q : \mathcal{F}^q(D) \to \mathcal{F}^{q+1}(D)$ and lattice cochain
complex $\mathcal{F}^*(D, w)$, sublevel $\mathcal{T}_0^+$-lifts $\Phi_{w, N}^q(\psi)$ and their
intertwining with $\partial_{q+1}$, and a two-vertex non-vanishing weighted coboundary witness.

## Main declarations
- `LatticeHomology.cubeWeightTPlus`, `LatticeHomology.cubeWeightCochain`,
  `LatticeHomology.plumbingCubeTPlus`,
  `LatticeHomology.PlumbingGraph.plumbingCubeTPlus_intersectionMatrix`: cubical
  $\mathcal{T}_0^+$-valuations $\tau_w(c)$, cochain evaluations $\mathrm{ev}_w^q$, plumbing
  valuations $\tau_{I, k}(c)$, and the bridge to `PlumbingCube.characteristicWeight`.
- `LatticeHomology.tPlusUPow_cubeWeightTPlus`, `LatticeHomology.X_pow_smul_cubeWeightTPlus`,
  `LatticeHomology.X_pow_smul_maxVertexWeight_cubeWeightTPlus`,
  `LatticeHomology.tPlusUPow_comp_cubeWeightCochain`,
  `LatticeHomology.IsCompatibleWeightOn.tPlusUPow_faceDropBack_cubeWeightTPlus`,
  `LatticeHomology.IsCompatibleWeightOn.tPlusUPow_faceDropFront_cubeWeightTPlus`,
  `LatticeHomology.tPlusUPow_faceDropBack_plumbingCubeTPlus`,
  `LatticeHomology.tPlusUPow_faceDropFront_plumbingCubeTPlus`: weight-shift and face-transition
  laws in $\mathcal{T}_0^+$.
- `LatticeHomology.CubeCochain`, `LatticeHomology.cubeWeightedCoboundary`,
  `LatticeHomology.cubeWeightedCoboundary_comp_cubeWeightedCoboundary`,
  `LatticeHomology.latticeCochainComplex`, `LatticeHomology.sublevelCochainLift`,
  `LatticeHomology.cubeWeightedCoboundary_sublevelCochainLift`: weighted cubical coboundary
  complex $\mathcal{F}^*(D, w)$ and sublevel cochain comparison.
- `LatticeHomology.originIndicatorCochainFinTwo`,
  `LatticeHomology.cubeWeightedCoboundary_sublevelCochainLift_originIndicator_fin_two`,
  `LatticeHomology.exists_cubeWeightedCoboundary_sublevelCochainLift_ne_zero_fin_two`: explicit
  two-vertex non-vanishing weighted coboundary witness on
  $[0, (1, 1)] \subseteq \mathbb{Z}^{\{0, 1\}}$.
-/

public section

namespace LatticeHomology
open TauCeti CategoryTheory

/-! ### Cubical $\mathcal{T}_0^+$-valuations and cochain evaluation -/

section Valuations
variable {V : Type*}

/-- Cubical $\mathcal{T}_0^+$-valuation $\tau_w(c) := [U^{-w(c)}] \in \mathcal{T}_0^+$ of a cube
$c \in \mathcal{Q}(V)$ with respect to a cube weight $w : \mathcal{Q}(V) \to \mathbb{Z}$. -/
noncomputable def cubeWeightTPlus (w : PlumbingCube V → ℤ) (c : PlumbingCube V) : TPlusElem :=
  tPlusIntGen (w c)

/-- Defining formula for `LatticeHomology.cubeWeightTPlus`. -/
theorem cubeWeightTPlus_def (w : PlumbingCube V → ℤ) (c : PlumbingCube V) :
    cubeWeightTPlus w c = tPlusIntGen (w c) := by rfl

/-- When $w(c) < 0$, the cubical $\mathcal{T}_0^+$-valuation $\tau_w(c)$ vanishes. -/
@[simp, grind =] theorem cubeWeightTPlus_of_neg {w : PlumbingCube V → ℤ} {c : PlumbingCube V}
    (hw : w c < 0) : cubeWeightTPlus w c = 0 := by
  rw [cubeWeightTPlus_def, tPlusIntGen_of_neg hw]

/-- The cubical $\mathcal{T}_0^+$-valuation $\tau_w(c)$ vanishes if and only if $w(c) < 0$. -/
@[simp, grind =] theorem cubeWeightTPlus_eq_zero_iff (w : PlumbingCube V → ℤ)
    (c : PlumbingCube V) : cubeWeightTPlus w c = 0 ↔ w c < 0 := by
  rw [cubeWeightTPlus_def, tPlusIntGen_eq_zero_iff]

/-- Every cubical $\mathcal{T}_0^+$-valuation $\tau_w(c)$ lies in the homogeneous submodule of
degree $2 w(c)$. -/
theorem cubeWeightTPlus_mem_tPlusHomogeneousSubmodule (w : PlumbingCube V → ℤ)
    (c : PlumbingCube V) :
    cubeWeightTPlus w c ∈ tPlusHomogeneousSubmodule (2 * w c) := by
  rw [cubeWeightTPlus_def]; exact tPlusIntGen_mem_tPlusHomogeneousSubmodule (w c)

/-- Acting by $U^a$ ($a \in \mathbb{N}$) on $\tau_w(c)$ shifts the cube weight by $-a$:
$U^a \cdot \tau_w(c) = \tau_{w - a}(c)$. -/
@[simp, grind =] theorem tPlusUPow_cubeWeightTPlus (w : PlumbingCube V → ℤ) (c : PlumbingCube V)
    (a : ℕ) :
    tPlusUPow a (cubeWeightTPlus w c) = cubeWeightTPlus (fun d ↦ w d - a) c := by
  rw [cubeWeightTPlus_def, cubeWeightTPlus_def, tPlusUPow_tPlusIntGen]

/-- Monomial scalar action $X^a \cdot \tau_w(c)$ ($a \in \mathbb{N}$) shifts the cube weight by
$-a$. -/
theorem X_pow_smul_cubeWeightTPlus (w : PlumbingCube V → ℤ) (c : PlumbingCube V) (a : ℕ) :
    (Polynomial.X ^ a : Polynomial ℤ) • cubeWeightTPlus w c =
      cubeWeightTPlus (fun d ↦ w d - a) c := by
  rw [X_pow_smul_tPlusElem, tPlusUPow_cubeWeightTPlus]

section DecidableV
variable [DecidableEq V]

/-- The $\mathbb{Z}$-linear cubical weight evaluation cochain
$\mathrm{ev}_w^q : \mathcal{C}_q(D) \to \mathcal{T}_0^+$ sending each $q$-cube generator
$c \subseteq D$ to $\tau_w(c) = [U^{-w(c)}]$. -/
noncomputable def cubeWeightCochain (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q : ℕ) :
    CubeChain D q →ₗ[ℤ] TPlusElem :=
  Finsupp.linearCombination ℤ (fun c ↦ cubeWeightTPlus w c.1)

/-- Defining formula for `LatticeHomology.cubeWeightCochain`. -/
theorem cubeWeightCochain_def (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q : ℕ) :
    cubeWeightCochain D w q = Finsupp.linearCombination ℤ (fun c ↦ cubeWeightTPlus w c.1) := by rfl

/-- Evaluating `LatticeHomology.cubeWeightCochain` on `Finsupp.single c a` yields
$a \cdot \tau_w(c)$. -/
@[simp, grind =] theorem cubeWeightCochain_single (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ)
    (q : ℕ) (c : {c : PlumbingCube V // c.dimension = q ∧ c.InDomain D}) (a : ℤ) :
    cubeWeightCochain D w q (Finsupp.single c a) = a • cubeWeightTPlus w c.1 := by
  rw [cubeWeightCochain_def, Finsupp.linearCombination_single]

/-- Evaluating `LatticeHomology.cubeWeightCochain` on `cubeChainSingle` for a $q$-cube
in $D$ yields $a \cdot \tau_w(c)$. -/
theorem cubeWeightCochain_cubeChainSingle (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q : ℕ)
    (c : PlumbingCube V) (hq : c.dimension = q) (hc : c.InDomain D) (a : ℤ) :
    cubeWeightCochain D w q (cubeChainSingle D q c a) = a • cubeWeightTPlus w c := by
  rw [cubeChainSingle_apply_of_mem D q c hq hc a, cubeWeightCochain_single]

/-- Monomial scalar action $X^a \cdot \tau_{w_{\max}}(c)$ ($a \in \mathbb{N}$) equals the
vertex-maximum valuation induced by the shifted vertex weight $w_0 - a$. -/
theorem X_pow_smul_maxVertexWeight_cubeWeightTPlus (w₀ : (V → ℤ) → ℤ) (c : PlumbingCube V)
    (a : ℕ) :
    (Polynomial.X ^ a : Polynomial ℤ) • cubeWeightTPlus (maxVertexWeight w₀) c =
      cubeWeightTPlus (maxVertexWeight (fun x ↦ w₀ x - a)) c := by
  rw [X_pow_smul_cubeWeightTPlus]; congr 1; ext d; exact (maxVertexWeight_sub_const w₀ a d).symm

/-- Composing the $q$-cochain weight evaluation $\mathrm{ev}_w^q$ with $U^a$ yields
$\mathrm{ev}_{w - a}^q$. -/
theorem tPlusUPow_comp_cubeWeightCochain (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q a : ℕ) :
    (tPlusUPow a).comp (cubeWeightCochain D w q) =
      cubeWeightCochain D (fun c ↦ w c - a) q := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    cubeWeightCochain_single, cubeWeightCochain_single, one_smul, one_smul,
    tPlusUPow_cubeWeightTPlus]

private lemma tPlusUPow_faceDropBack_cubeWeightTPlus_of_le {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j : V} (hle : w (c.eraseDirection j) ≤ w c) :
    tPlusUPow (faceDropBack w c j) (cubeWeightTPlus w c) =
      cubeWeightTPlus w (c.eraseDirection j) := by
  rw [tPlusUPow_cubeWeightTPlus, cubeWeightTPlus_def, cubeWeightTPlus_def,
    natCast_faceDropBack_of_le hle]
  congr 1; ring

private lemma tPlusUPow_faceDropFront_cubeWeightTPlus_of_le {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j : V} (hle : w (c.frontFace j) ≤ w c) :
    tPlusUPow (faceDropFront w c j) (cubeWeightTPlus w c) =
      cubeWeightTPlus w (c.frontFace j) := by
  rw [tPlusUPow_cubeWeightTPlus, cubeWeightTPlus_def, cubeWeightTPlus_def,
    natCast_faceDropFront_of_le hle]
  congr 1; ring

/-- Back-face transition law in $\mathcal{T}_0^+$ for a compatible cube weight $w$ on $D$:
for $c \subseteq D$ and $j \in c.\mathrm{directions}$,
$U^{\Delta_w^-(c, j)} \cdot \tau_w(c) = \tau_w(\partial_j^-(c))$. -/
theorem IsCompatibleWeightOn.tPlusUPow_faceDropBack_cubeWeightTPlus {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) :
    tPlusUPow (faceDropBack w c j) (cubeWeightTPlus w c) =
      cubeWeightTPlus w (c.eraseDirection j) :=
  tPlusUPow_faceDropBack_cubeWeightTPlus_of_le (hw.eraseDirection_le hc hj)

/-- Polynomial-monomial form of the back-face transition law for a compatible cube weight $w$:
$X^{\Delta_w^-(c, j)} \cdot \tau_w(c) = \tau_w(\partial_j^-(c))$. -/
theorem IsCompatibleWeightOn.X_pow_faceDropBack_smul_cubeWeightTPlus {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) :
    (Polynomial.X ^ faceDropBack w c j : Polynomial ℤ) • cubeWeightTPlus w c =
      cubeWeightTPlus w (c.eraseDirection j) := by
  rw [X_pow_smul_tPlusElem, IsCompatibleWeightOn.tPlusUPow_faceDropBack_cubeWeightTPlus hw hc hj]

/-- Front-face transition law in $\mathcal{T}_0^+$ for a compatible cube weight $w$ on $D$:
for $c \subseteq D$ and $j \in c.\mathrm{directions}$,
$U^{\Delta_w^+(c, j)} \cdot \tau_w(c) = \tau_w(\partial_j^+(c))$. -/
theorem IsCompatibleWeightOn.tPlusUPow_faceDropFront_cubeWeightTPlus {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) :
    tPlusUPow (faceDropFront w c j) (cubeWeightTPlus w c) =
      cubeWeightTPlus w (c.frontFace j) :=
  tPlusUPow_faceDropFront_cubeWeightTPlus_of_le (hw.frontFace_le hc hj)

/-- Polynomial-monomial form of the front-face transition law for a compatible cube weight $w$:
$X^{\Delta_w^+(c, j)} \cdot \tau_w(c) = \tau_w(\partial_j^+(c))$. -/
theorem IsCompatibleWeightOn.X_pow_faceDropFront_smul_cubeWeightTPlus {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) :
    (Polynomial.X ^ faceDropFront w c j : Polynomial ℤ) • cubeWeightTPlus w c =
      cubeWeightTPlus w (c.frontFace j) := by
  rw [X_pow_smul_tPlusElem, IsCompatibleWeightOn.tPlusUPow_faceDropFront_cubeWeightTPlus hw hc hj]

end DecidableV

section PlumbingValuations
variable [Fintype V] [DecidableEq V]

/-- Plumbing cubical $\mathcal{T}_0^+$-valuation $\tau_{I, k}(c) := \tau_{w_{I, k}}(c) =
[U^{-w_{I, k}(c)}] \in \mathcal{T}_0^+$ associated to $(I, k) \in \mathrm{Mat}_{V \times
V}(\mathbb{Z}) \times \mathbb{Z}^V$. -/
noncomputable def plumbingCubeTPlus (I : Matrix V V ℤ) (k : V → ℤ) (c : PlumbingCube V) :
    TPlusElem :=
  cubeWeightTPlus (plumbingCubeWeight I k) c

/-- Defining formula for `LatticeHomology.plumbingCubeTPlus`. -/
theorem plumbingCubeTPlus_def (I : Matrix V V ℤ) (k : V → ℤ) (c : PlumbingCube V) :
    plumbingCubeTPlus I k c = cubeWeightTPlus (plumbingCubeWeight I k) c := by rfl

/-- On the origin $0$-cube $(0, \emptyset)$, the plumbing $\mathcal{T}_0^+$-valuation equals
$U^0$. -/
@[simp, grind =] theorem plumbingCubeTPlus_zero_empty (I : Matrix V V ℤ) (k : V → ℤ) :
    plumbingCubeTPlus I k ⟨0, ∅⟩ = tPlusGen 0 := by
  rw [plumbingCubeTPlus_def, cubeWeightTPlus_def, plumbingCubeWeight_empty,
    plumbingVertexWeight_zero]
  exact tPlusIntGen_natCast 0

/-- Unconditional back-face transition law for `LatticeHomology.plumbingCubeTPlus` along any
direction $j \in V$: $U^{\Delta_{w_{I, k}}^-(c, j)} \cdot \tau_{I, k}(c) =
\tau_{I, k}(\partial_j^-(c))$. -/
theorem tPlusUPow_faceDropBack_plumbingCubeTPlus (I : Matrix V V ℤ) (k : V → ℤ)
    (c : PlumbingCube V) (j : V) :
    tPlusUPow (faceDropBack (plumbingCubeWeight I k) c j) (plumbingCubeTPlus I k c) =
      plumbingCubeTPlus I k (c.eraseDirection j) :=
  tPlusUPow_faceDropBack_cubeWeightTPlus_of_le (plumbingCubeWeight_eraseDirection_le I k c j)

/-- Polynomial-monomial form of the unconditional back-face transition law for
`LatticeHomology.plumbingCubeTPlus`. -/
theorem X_pow_faceDropBack_smul_plumbingCubeTPlus (I : Matrix V V ℤ) (k : V → ℤ)
    (c : PlumbingCube V) (j : V) :
    (Polynomial.X ^ faceDropBack (plumbingCubeWeight I k) c j : Polynomial ℤ) •
        plumbingCubeTPlus I k c =
      plumbingCubeTPlus I k (c.eraseDirection j) := by
  rw [X_pow_smul_tPlusElem, tPlusUPow_faceDropBack_plumbingCubeTPlus]

/-- Unconditional front-face transition law for `LatticeHomology.plumbingCubeTPlus` along any
present direction $j \in c.\mathrm{directions}$:
$U^{\Delta_{w_{I, k}}^+(c, j)} \cdot \tau_{I, k}(c) = \tau_{I, k}(\partial_j^+(c))$. -/
theorem tPlusUPow_faceDropFront_plumbingCubeTPlus (I : Matrix V V ℤ) (k : V → ℤ)
    (c : PlumbingCube V) {j : V} (hj : j ∈ c.directions) :
    tPlusUPow (faceDropFront (plumbingCubeWeight I k) c j) (plumbingCubeTPlus I k c) =
      plumbingCubeTPlus I k (c.frontFace j) :=
  tPlusUPow_faceDropFront_cubeWeightTPlus_of_le (plumbingCubeWeight_frontFace_le I k c hj)

/-- Polynomial-monomial form of the unconditional front-face transition law for
`LatticeHomology.plumbingCubeTPlus` along $j \in c.\mathrm{directions}$. -/
theorem X_pow_faceDropFront_smul_plumbingCubeTPlus (I : Matrix V V ℤ) (k : V → ℤ)
    (c : PlumbingCube V) {j : V} (hj : j ∈ c.directions) :
    (Polynomial.X ^ faceDropFront (plumbingCubeWeight I k) c j : Polynomial ℤ) •
        plumbingCubeTPlus I k c =
      plumbingCubeTPlus I k (c.frontFace j) := by
  rw [X_pow_smul_tPlusElem, tPlusUPow_faceDropFront_plumbingCubeTPlus I k c hj]

end PlumbingValuations
end Valuations

namespace PlumbingGraph
/-- On `P.intersectionMatrix`, `LatticeHomology.plumbingCubeTPlus` agrees with
`LatticeHomology.cubeWeightTPlus` of `PlumbingCube.characteristicWeight`. -/
@[simp, grind =] theorem plumbingCubeTPlus_intersectionMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (P : PlumbingGraph V) (k : P.characteristicVectors) (c : PlumbingCube V) :
    plumbingCubeTPlus P.intersectionMatrix k.val c =
      cubeWeightTPlus (PlumbingCube.characteristicWeight P k) c := by
  rw [plumbingCubeTPlus_def, PlumbingCube.plumbingCubeWeight_intersectionMatrix_eq]
end PlumbingGraph

/-! ### Weighted cubical coboundary complex $\mathcal{F}^*(D, w)$ and sublevel cochain comparison -/

section WeightedCoboundary
variable {V : Type*}

/-- Pointwise $\mathbb{Z}[U]$-module
$\mathcal{F}^q(D) := \mathrm{Hom}_{\mathbb{Z}}(\mathcal{C}_q(D), \mathcal{T}_0^+)$ of
$\mathcal{T}_0^+$-valued cubical $q$-cochains on $D \subseteq \mathbb{Z}^V$. -/
abbrev CubeCochain [DecidableEq V] (D : Set (V → ℤ)) (q : ℕ) : Type _ :=
  CubeChain D q →ₗ[ℤ] TPlusElem

/-- Sublevel $\mathcal{T}_0^+$-lift $\Phi_{w, N}^q(\psi) \in \mathcal{F}^q(D)$ of an integer
$q$-cochain $\psi : \mathcal{C}_q(D) \to \mathbb{Z}$ at level $N \in \mathbb{Z}$, sending each
$q$-cube generator $c \subseteq D$ to $\psi(c) \cdot [U^{-(N - w(c))}]$. -/
noncomputable def sublevelCochainLift [DecidableEq V] (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ)
    (N : ℤ) (q : ℕ) (ψ : CubeChain D q →ₗ[ℤ] ℤ) : CubeCochain D q :=
  Finsupp.linearCombination ℤ fun c ↦ ψ (Finsupp.single c 1) • tPlusIntGen (N - w c.1)

/-- Defining formula for `LatticeHomology.sublevelCochainLift`. -/
theorem sublevelCochainLift_def [DecidableEq V] (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ)
    (N : ℤ) (q : ℕ) (ψ : CubeChain D q →ₗ[ℤ] ℤ) :
    sublevelCochainLift D w N q ψ =
      Finsupp.linearCombination ℤ fun c ↦ ψ (Finsupp.single c 1) • tPlusIntGen (N - w c.1) := by
  rfl

/-- Evaluating `LatticeHomology.sublevelCochainLift` on `Finsupp.single c a` yields
$\psi(\mathrm{single}\, c\, a) \cdot [U^{-(N - w(c))}]$. -/
@[simp, grind =] theorem sublevelCochainLift_single [DecidableEq V] (D : Set (V → ℤ))
    (w : PlumbingCube V → ℤ) (N : ℤ) (q : ℕ) (ψ : CubeChain D q →ₗ[ℤ] ℤ)
    (c : {c : PlumbingCube V // c.dimension = q ∧ c.InDomain D}) (a : ℤ) :
    sublevelCochainLift D w N q ψ (Finsupp.single c a) =
      ψ (Finsupp.single c a) • tPlusIntGen (N - w c.1) := by
  have ha : Finsupp.single c a = a • Finsupp.single c 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [ha, map_smul, map_smul, sublevelCochainLift_def, Finsupp.linearCombination_single, one_smul,
    smul_eq_mul, mul_smul]

/-- Evaluating `LatticeHomology.sublevelCochainLift` on `cubeChainSingle` for a $q$-cube
$c$ in $D$. -/
theorem sublevelCochainLift_cubeChainSingle [DecidableEq V] (D : Set (V → ℤ))
    (w : PlumbingCube V → ℤ) (N : ℤ) (q : ℕ) (ψ : CubeChain D q →ₗ[ℤ] ℤ) (c : PlumbingCube V)
    (hq : c.dimension = q) (hc : c.InDomain D) (a : ℤ) :
    sublevelCochainLift D w N q ψ (cubeChainSingle D q c a) =
      ψ (cubeChainSingle D q c a) • tPlusIntGen (N - w c) := by
  rw [cubeChainSingle_apply_of_mem D q c hq hc a, sublevelCochainLift_single]

section LinearOrderedV
variable [LinearOrder V]

/-- Némethi's $\mathbb{Z}[U]$-linear weighted cubical coboundary operator
$\delta_w^q : \mathcal{F}^q(D) \to \mathcal{F}^{q+1}(D)$ associated to a cube weight
$w : \mathcal{Q}(V) \to \mathbb{Z}$. -/
noncomputable def cubeWeightedCoboundary (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q : ℕ) :
    CubeCochain D q →ₗ[Polynomial ℤ] CubeCochain D (q + 1) where
  toFun φ :=
    Finsupp.linearCombination ℤ fun c ↦
      ∑ j ∈ c.1.directions,
        faceSign c.1.directions j •
          (tPlusUPow (faceDropFront w c.1 j) (φ (cubeChainSingle D q (c.1.frontFace j) 1)) -
            tPlusUPow (faceDropBack w c.1 j) (φ (cubeChainSingle D q (c.1.eraseDirection j) 1)))
  map_add' φ₁ φ₂ := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, sub_add_sub_comm]
  map_smul' p φ := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, tPlusUPow_smul_polynomial, ← smul_sub,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (faceSign c.1.directions j) p _

/-- Defining formula for `LatticeHomology.cubeWeightedCoboundary` evaluated on a cochain
$\varphi$. -/
theorem cubeWeightedCoboundary_def (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q : ℕ)
    (φ : CubeCochain D q) :
    cubeWeightedCoboundary D w q φ =
      Finsupp.linearCombination ℤ fun c ↦
        ∑ j ∈ c.1.directions,
          faceSign c.1.directions j •
            (tPlusUPow (faceDropFront w c.1 j) (φ (cubeChainSingle D q (c.1.frontFace j) 1)) -
              tPlusUPow (faceDropBack w c.1 j)
                (φ (cubeChainSingle D q (c.1.eraseDirection j) 1))) := by rfl

/-- Evaluating `LatticeHomology.cubeWeightedCoboundary` on `Finsupp.single c a`. -/
@[simp, grind =] theorem cubeWeightedCoboundary_single (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ)
    (q : ℕ) (φ : CubeCochain D q)
    (c : {c : PlumbingCube V // c.dimension = q + 1 ∧ c.InDomain D}) (a : ℤ) :
    cubeWeightedCoboundary D w q φ (Finsupp.single c a) =
      a • ∑ j ∈ c.1.directions,
        faceSign c.1.directions j •
          (tPlusUPow (faceDropFront w c.1 j) (φ (cubeChainSingle D q (c.1.frontFace j) 1)) -
            tPlusUPow (faceDropBack w c.1 j)
              (φ (cubeChainSingle D q (c.1.eraseDirection j) 1))) := by
  rw [cubeWeightedCoboundary_def, Finsupp.linearCombination_single]

/-- Action of `LatticeHomology.cubeWeightedCoboundary` on a single $(q+1)$-cube generator
`cubeChainSingle`. -/
theorem cubeWeightedCoboundary_apply_single (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) (q : ℕ)
    (φ : CubeCochain D q) (c : PlumbingCube V) (hq : c.dimension = q + 1) (hc : c.InDomain D) :
    cubeWeightedCoboundary D w q φ (cubeChainSingle D (q + 1) c 1) =
      ∑ j ∈ c.directions,
        faceSign c.directions j •
          (tPlusUPow (faceDropFront w c j) (φ (cubeChainSingle D q (c.frontFace j) 1)) -
            tPlusUPow (faceDropBack w c j) (φ (cubeChainSingle D q (c.eraseDirection j) 1))) := by
  rw [cubeChainSingle_apply_of_mem D (q + 1) c hq hc 1, cubeWeightedCoboundary_single, one_smul]

/-- Square-zero law for Némethi's weighted cubical coboundary: for any compatible cube weight $w$
on $D$, $\delta_w^{q+1} \circ \delta_w^q = 0$. -/
theorem cubeWeightedCoboundary_comp_cubeWeightedCoboundary {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) (q : ℕ) :
    (cubeWeightedCoboundary D w (q + 1)).comp (cubeWeightedCoboundary D w q) = 0 := by
  ext φ : 1
  refine Finsupp.lhom_ext' fun ⟨c, hq, hc⟩ ↦ LinearMap.ext_ring ?_
  have hsingle :
      Finsupp.single
        (⟨c, hq, hc⟩ : {d : PlumbingCube V // d.dimension = (q + 1) + 1 ∧ d.InDomain D})
        (1 : ℤ) = cubeChainSingle D ((q + 1) + 1) c 1 :=
    (cubeChainSingle_apply_of_mem D ((q + 1) + 1) c hq hc 1).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, Finsupp.lsingle_apply, hsingle,
    cubeWeightedCoboundary_apply_single D w (q + 1) _ c hq hc]
  refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    (Finset.sum_sum_erase_eq_zero
      (f := fun j k ↦ (faceSign c.directions j * faceSign (c.directions.erase j) k) •
        ((tPlusUPow (faceDropFront w c j + faceDropFront w (c.frontFace j) k)
            (φ (cubeChainSingle D q ((c.frontFace j).frontFace k) 1)) -
          tPlusUPow (faceDropFront w c j + faceDropBack w (c.frontFace j) k)
            (φ (cubeChainSingle D q ((c.frontFace j).eraseDirection k) 1))) -
        (tPlusUPow (faceDropBack w c j + faceDropFront w (c.eraseDirection j) k)
            (φ (cubeChainSingle D q ((c.eraseDirection j).frontFace k) 1)) -
          tPlusUPow (faceDropBack w c j + faceDropBack w (c.eraseDirection j) k)
            (φ (cubeChainSingle D q ((c.eraseDirection j).eraseDirection k) 1)))))
      c.directions
      fun j hj k hk hjk ↦ ?_)
  · have hdf : (c.frontFace j).dimension = q + 1 := by
      have h1 := c.dimension_frontFace_of_mem hj; omega
    have hdb : (c.eraseDirection j).dimension = q + 1 := by
      have h1 := c.dimension_eraseDirection_of_mem hj; omega
    rw [cubeWeightedCoboundary_apply_single D w q φ (c.frontFace j) hdf (hc.frontFace hj),
      cubeWeightedCoboundary_apply_single D w q φ (c.eraseDirection j) hdb (hc.eraseDirection j),
      PlumbingCube.frontFace_directions, PlumbingCube.eraseDirection_directions,
      map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    have hcomp : ∀ a b : ℕ, ∀ x : TPlusElem,
        tPlusUPow a (tPlusUPow b x) = tPlusUPow (a + b) x := fun a b x ↦ by
      rw [tPlusUPow_add, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [LinearMap.map_smul, map_sub, hcomp, smul_sub, mul_smul]
  · have hkj_f : k ∈ (c.frontFace j).directions := by
      rw [PlumbingCube.frontFace_directions]; exact Finset.mem_erase.mpr ⟨hjk.symm, hk⟩
    have hkj_b : k ∈ (c.eraseDirection j).directions := by
      rw [PlumbingCube.eraseDirection_directions]; exact Finset.mem_erase.mpr ⟨hjk.symm, hk⟩
    have hjk_f : j ∈ (c.frontFace k).directions := by
      rw [PlumbingCube.frontFace_directions]; exact Finset.mem_erase.mpr ⟨hjk, hj⟩
    have hjk_b : j ∈ (c.eraseDirection k).directions := by
      rw [PlumbingCube.eraseDirection_directions]; exact Finset.mem_erase.mpr ⟨hjk, hj⟩
    have hff := faceDropFront_add_frontFace (hw.frontFace_le hc hj)
      (hw.frontFace_le (hc.frontFace hj) hkj_f) (hw.frontFace_le hc hk)
      (hw.frontFace_le (hc.frontFace hk) hjk_f)
    have hfb := faceDropBack_add_frontFace (hw.frontFace_le hc hj)
      (hw.eraseDirection_le (hc.frontFace hj) hkj_f) (hw.eraseDirection_le hc hk)
      (hw.frontFace_le (hc.eraseDirection k) hjk_b)
    have hbf := faceDropFront_add_eraseDirection (hw.eraseDirection_le hc hj)
      (hw.frontFace_le (hc.eraseDirection j) hkj_b) (hw.frontFace_le hc hk)
      (hw.eraseDirection_le (hc.frontFace hk) hjk_f)
    have hbb := faceDropBack_add_eraseDirection (hw.eraseDirection_le hc hj)
      (hw.eraseDirection_le (hc.eraseDirection j) hkj_b) (hw.eraseDirection_le hc hk)
      (hw.eraseDirection_le (hc.eraseDirection k) hjk_b)
    rw [hff, hfb, hbf, hbb, c.frontFace_frontFace k j, c.frontFace_eraseDirection j k,
      (c.frontFace_eraseDirection k j).symm, c.eraseDirection_eraseDirection k j]
    set A := tPlusUPow (faceDropFront w c k + faceDropFront w (c.frontFace k) j)
      (φ (cubeChainSingle D q ((c.frontFace k).frontFace j) 1))
    set B := tPlusUPow (faceDropBack w c k + faceDropFront w (c.eraseDirection k) j)
      (φ (cubeChainSingle D q ((c.eraseDirection k).frontFace j) 1))
    set C := tPlusUPow (faceDropFront w c k + faceDropBack w (c.frontFace k) j)
      (φ (cubeChainSingle D q ((c.frontFace k).eraseDirection j) 1))
    set E := tPlusUPow (faceDropBack w c k + faceDropBack w (c.eraseDirection k) j)
      (φ (cubeChainSingle D q ((c.eraseDirection k).eraseDirection j) 1))
    have hterm : (A - C) - (B - E) = (A - B) - (C - E) := by abel
    rw [hterm, ← add_smul, faceSign_mul_faceSign_erase_add_comm hj hk hjk, zero_smul]

/-- Némethi's cubical lattice cochain complex $\mathcal{F}^*(D, w)$ associated to a compatible cube
weight $w$ on $D \subseteq \mathbb{Z}^V$, bundled as a `CochainComplex` of $\mathbb{Z}[U]$-modules.
-/
@[expose] noncomputable def latticeCochainComplex {D : Set (V → ℤ)} {w : PlumbingCube V → ℤ}
    (hw : IsCompatibleWeightOn D w) :
    CochainComplex (ModuleCat (Polynomial ℤ)) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of (Polynomial ℤ) (CubeCochain D q))
    (fun q ↦ ModuleCat.ofHom (cubeWeightedCoboundary D w q))
    (fun q ↦ by
      rw [← ModuleCat.ofHom_comp, cubeWeightedCoboundary_comp_cubeWeightedCoboundary hw q,
        ModuleCat.ofHom_zero])

/-- Degree-$q$ object of `LatticeHomology.latticeCochainComplex` is the $\mathbb{Z}[U]$-module
`LatticeHomology.CubeCochain D q`. -/
@[simp, grind =] theorem latticeCochainComplex_X {D : Set (V → ℤ)} {w : PlumbingCube V → ℤ}
    (hw : IsCompatibleWeightOn D w) (q : ℕ) :
    (latticeCochainComplex hw).X q = ModuleCat.of (Polynomial ℤ) (CubeCochain D q) := rfl

/-- Weighted coboundary differential $\delta_w^q : \mathcal{F}^q(D) \to \mathcal{F}^{q+1}(D)$ of
`LatticeHomology.latticeCochainComplex` in degree $q$. -/
@[simp, grind =] theorem latticeCochainComplex_d {D : Set (V → ℤ)} {w : PlumbingCube V → ℤ}
    (hw : IsCompatibleWeightOn D w) (q : ℕ) :
    (latticeCochainComplex hw).d q (q + 1) =
      ModuleCat.ofHom (cubeWeightedCoboundary D w q) := by
  simp [latticeCochainComplex]

/-- Intertwining of `LatticeHomology.sublevelCochainLift` with `cubeBoundary` and
`LatticeHomology.cubeWeightedCoboundary`: for any compatible cube weight $w$ on $D$,
$\delta_w^q(\Phi_{w, N}^q(\psi)) = \Phi_{w, N}^{q+1}(\psi \circ \partial_{q+1})$. -/
theorem cubeWeightedCoboundary_sublevelCochainLift {D : Set (V → ℤ)} {w : PlumbingCube V → ℤ}
    (hw : IsCompatibleWeightOn D w) (N : ℤ) (q : ℕ) (ψ : CubeChain D q →ₗ[ℤ] ℤ) :
    cubeWeightedCoboundary D w q (sublevelCochainLift D w N q ψ) =
      sublevelCochainLift D w N (q + 1) (ψ.comp (cubeBoundary D (q + 1))) := by
  refine Finsupp.lhom_ext' fun ⟨c, hq, hc⟩ ↦ LinearMap.ext_ring ?_
  have hsingle :
      Finsupp.single (⟨c, hq, hc⟩ : {d : PlumbingCube V // d.dimension = q + 1 ∧ d.InDomain D})
        (1 : ℤ) = cubeChainSingle D (q + 1) c 1 :=
    (cubeChainSingle_apply_of_mem D (q + 1) c hq hc 1).symm
  have hbound : (ψ.comp (cubeBoundary D (q + 1))) (cubeChainSingle D (q + 1) c 1) =
      ψ (∑ j ∈ c.directions,
        (cubeChainSingle D q (c.frontFace j) (1 * faceSign c.directions j) -
          cubeChainSingle D q (c.eraseDirection j) (1 * faceSign c.directions j))) :=
    congrArg ψ (cubeBoundary_cubeChainSingle D (q + 1) c hq hc 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, hsingle,
    cubeWeightedCoboundary_apply_single D w q _ c hq hc,
    sublevelCochainLift_cubeChainSingle D w N (q + 1) _ c hq hc 1,
    hbound, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdf : (c.frontFace j).dimension = q := by
    have h1 := c.dimension_frontFace_of_mem hj; omega
  have hdb : (c.eraseDirection j).dimension = q := by
    have h1 := c.dimension_eraseDirection_of_mem hj; omega
  have hf_shift : N - w (c.frontFace j) - (faceDropFront w c j : ℤ) = N - w c := by
    rw [natCast_faceDropFront_of_le (hw.frontFace_le hc hj)]; ring
  have hb_shift : N - w (c.eraseDirection j) - (faceDropBack w c j : ℤ) = N - w c := by
    rw [natCast_faceDropBack_of_le (hw.eraseDirection_le hc hj)]; ring
  rw [sublevelCochainLift_cubeChainSingle D w N q ψ (c.frontFace j) hdf (hc.frontFace hj) 1,
    sublevelCochainLift_cubeChainSingle D w N q ψ (c.eraseDirection j) hdb (hc.eraseDirection j) 1,
    LinearMap.map_smul, LinearMap.map_smul, tPlusUPow_tPlusIntGen, tPlusUPow_tPlusIntGen,
    hf_shift, hb_shift, map_sub, mul_comm 1 (faceSign c.directions j),
    ← smul_eq_mul (faceSign c.directions j) 1, LinearMap.map_smul, LinearMap.map_smul, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← sub_smul, ← mul_smul, mul_sub]

end LinearOrderedV
end WeightedCoboundary

/-! ### Two-vertex non-vanishing weighted coboundary witness -/

section Examples

/-- Indicator $0$-cochain $\psi_0 : \mathcal{C}_0([0, (1, 1)]) \to \mathbb{Z}$ of the origin
$0$-cube $(0, \emptyset)$ on $\{0, 1\}$, sending $(0, \emptyset)$ to $1$ and $(x, \emptyset)$
($x \neq 0$) to $0$. -/
noncomputable def originIndicatorCochainFinTwo :
    CubeChain (Set.Icc (0 : Fin 2 → ℤ) 1) 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun c ↦ if c.1.base = 0 then 1 else 0

/-- Defining formula for `LatticeHomology.originIndicatorCochainFinTwo`. -/
theorem originIndicatorCochainFinTwo_def :
    originIndicatorCochainFinTwo =
      Finsupp.linearCombination ℤ
        (fun c : {c : PlumbingCube (Fin 2) // c.dimension = 0 ∧ c.InDomain (Set.Icc 0 1)} ↦
          if c.1.base = 0 then (1 : ℤ) else 0) := by rfl

/-- Evaluating `LatticeHomology.originIndicatorCochainFinTwo` on `Finsupp.single c a` returns
$a$ when $c.\mathrm{base} = 0$ and $0$ otherwise. -/
@[simp, grind =] theorem originIndicatorCochainFinTwo_single
    (c : {c : PlumbingCube (Fin 2) // c.dimension = 0 ∧ c.InDomain (Set.Icc (0 : Fin 2 → ℤ) 1)})
    (a : ℤ) :
    originIndicatorCochainFinTwo (Finsupp.single c a) = if c.1.base = 0 then a else 0 := by
  rw [originIndicatorCochainFinTwo_def, Finsupp.linearCombination_single]; split_ifs <;> simp

/-- Explicit evaluation of $\delta_w^0(\Phi_{w, 1}^0(\psi_0))$ on the $1$-cube $(0, \{0\})
\subseteq [0, (1, 1)] \subseteq \mathbb{Z}^{\{0, 1\}}$ for the dimension weight $w(c) = \dim(c)$,
yielding $-U^0 = -\mathrm{tPlusGen}\, 0$. -/
theorem cubeWeightedCoboundary_sublevelCochainLift_originIndicator_fin_two :
    cubeWeightedCoboundary (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) 0
        (sublevelCochainLift (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) 1 0
          originIndicatorCochainFinTwo)
        (cubeChainSingle (Set.Icc (0 : Fin 2 → ℤ) 1) 1 ⟨0, {0}⟩ 1) =
      -tPlusGen 0 := by
  let D : Set (Fin 2 → ℤ) := Set.Icc 0 1
  let w : PlumbingCube (Fin 2) → ℤ := fun c ↦ (c.dimension : ℤ)
  let e : PlumbingCube (Fin 2) := ⟨0, {0}⟩
  have he_dim : e.dimension = 1 := by simp [e]
  have he_dom : e.InDomain D := PlumbingCube.inDomain_Icc_zero_one {0}
  have hf_dim : (e.frontFace 0).dimension = 0 := by simp [e]
  have hb_dim : (e.eraseDirection 0).dimension = 0 := by simp [e]
  have hf_dom : (e.frontFace 0).InDomain D := he_dom.frontFace (Finset.mem_singleton_self 0)
  have hb_dom : (e.eraseDirection 0).InDomain D := he_dom.eraseDirection 0
  rw [cubeWeightedCoboundary_apply_single D w 0 _ e he_dim he_dom]
  have hdirs : e.directions = {0} := rfl
  rw [hdirs, Finset.sum_singleton]
  have hsign : faceSign ({0} : Finset (Fin 2)) 0 = 1 := by
    rw [faceSign_def]
    have hfilt : ({0} : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ := by ext x; simp
    rw [hfilt, Finset.card_empty, pow_zero]
  have hdrop_f : faceDropFront w e 0 = 1 := by rw [faceDropFront_def]; simp [w, e]
  have hdrop_b : faceDropBack w e 0 = 1 := by rw [faceDropBack_def]; simp [w, e]
  have hf_base : (e.frontFace 0).base ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [e] at h0
  have hb_base : (e.eraseDirection 0).base = 0 := e.eraseDirection_base 0
  rw [hsign, one_smul, hdrop_f, hdrop_b,
    sublevelCochainLift_cubeChainSingle D w 1 0 originIndicatorCochainFinTwo (e.frontFace 0)
      hf_dim hf_dom 1,
    sublevelCochainLift_cubeChainSingle D w 1 0 originIndicatorCochainFinTwo (e.eraseDirection 0)
      hb_dim hb_dom 1,
    cubeChainSingle_apply_of_mem D 0 (e.frontFace 0) hf_dim hf_dom 1,
    cubeChainSingle_apply_of_mem D 0 (e.eraseDirection 0) hb_dim hb_dom 1,
    originIndicatorCochainFinTwo_single, originIndicatorCochainFinTwo_single,
    ite_eq_right hf_base, ite_eq_left hb_base]
  have hwb : w (e.eraseDirection 0) = 0 := by simp [w, e]
  rw [zero_smul, map_zero, zero_sub, one_smul, hwb, sub_zero, tPlusUPow_tPlusIntGen,
    show (1 : ℤ) - (1 : ℕ) = ((0 : ℕ) : ℤ) by norm_num, tPlusIntGen_natCast]

/-- Non-vanishing witness on `Fin 2` and $[0, (1, 1)]$: for the compatible dimension weight
$w(c) = \dim(c)$ and level $N = 1$, there exists an integer $0$-cochain $\psi_0$ whose sublevel
lift has non-zero weighted coboundary $\delta_w^0(\Phi_{w, 1}^0(\psi_0)) \neq 0$, evaluating to
$-U^0$ on $(0, \{0\})$. -/
theorem exists_cubeWeightedCoboundary_sublevelCochainLift_ne_zero_fin_two :
    IsCompatibleWeightOn (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) ∧
      ∃ ψ₀ : CubeChain (Set.Icc (0 : Fin 2 → ℤ) 1) 0 →ₗ[ℤ] ℤ,
        cubeWeightedCoboundary (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) 0
            (sublevelCochainLift (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) 1 0 ψ₀)
            (cubeChainSingle (Set.Icc (0 : Fin 2 → ℤ) 1) 1 ⟨0, {0}⟩ 1) = -tPlusGen 0 ∧
          cubeWeightedCoboundary (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) 0
            (sublevelCochainLift (Set.Icc (0 : Fin 2 → ℤ) 1) (fun c ↦ (c.dimension : ℤ)) 1 0 ψ₀) ≠
              0 := by
  refine ⟨isCompatibleWeightOn_dimension <|
      (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc (0 : ℤ) 1).subset
        fun _ hx i _ ↦ ⟨hx.1 i, hx.2 i⟩,
    originIndicatorCochainFinTwo,
    cubeWeightedCoboundary_sublevelCochainLift_originIndicator_fin_two, fun hzero ↦ ?_⟩
  have heval := congrArg
    (fun φ : CubeCochain (Set.Icc (0 : Fin 2 → ℤ) 1) 1 ↦
      φ (cubeChainSingle (Set.Icc (0 : Fin 2 → ℤ) 1) 1 ⟨0, {0}⟩ 1) 0) hzero
  rw [cubeWeightedCoboundary_sublevelCochainLift_originIndicator_fin_two, LinearMap.zero_apply,
    TPlusElem.neg_apply, tPlusGen_self, TPlusElem.zero_apply] at heval
  omega

end Examples

end LatticeHomology
