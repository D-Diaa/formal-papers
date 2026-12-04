module

public import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
public import PaperLib.NumberTheory.Transcendental.PilaWilkie.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Geometry.RealAlgebraic.Nash.Basic

import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import TauCeti.Geometry.RealAlgebraic.Nash.Graph
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Core Definitions for O-Minimal Reparameterization and Pila–Wilkie Counting

Paper-independent foundational definitions for the Yomdin–Gromov $C^r$ reparameterization theorem,
the Bombieri–Pila determinant method on open unit cubes, and Pila–Wilkie regular Nash block
families over an arbitrary geometric o-minimal structure `Real.OMinimalStructure` on $\mathbb{R}$.

## Main definitions

- `PaperLib.Real.posUnitCube`: the open positive unit cube $(0, 1)^m \subseteq \mathbb{R}^m$.
- `PaperLib.Real.IsSmoothBoundedParam`: $C^r$ maps on $(0, 1)^m$ with uniformly bounded iterated
  Fréchet derivatives up to order $r$.
- `PaperLib.Real.OMinimalStructure.HasFiberDimLe`: fiber-dimension bound $\dim X_w \le m$ for
  definable families.
- `PaperLib.Real.OMinimalStructure.HasUniformReparameterization`: uniform definable $C^r$
  $m$-reparameterizations for definable families.
- `PaperLib.Real.OMinimalStructure.IsRegularBlock`,
  `PaperLib.Real.OMinimalStructure.IsDefinableBlockFamily`: connected definable Nash blocks and
  definable families of regular blocks.

## Main results

- `PaperLib.Real.OMinimalStructure.isDefinable_posUnitCube`: definability of $(0, 1)^m$ in every
  o-minimal structure.
- `PaperLib.Real.IsSmoothBoundedParam.of_le`, `PaperLib.Real.IsSmoothBoundedParam.mono_bound`,
  `PaperLib.Real.IsSmoothBoundedParam.const`, `PaperLib.Real.IsSmoothBoundedParam.comp_proj`:
  closure and functoriality of $C^r$-bounded parameterizations.
- `PaperLib.Real.OMinimalStructure.IsRegularBlock.subset_algebraicPart`: every positive-dimensional
  regular Nash block in $X$ lies in `Real.algebraicPart X`.

## References

- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
- J. Pila, *On the algebraic points of a definable set*, Selecta Math. (N.S.) 15 (2009), no. 1,
  151–170.
- L. van den Dries, *Tame Topology and o-Minimal Structures*, London Math. Soc. Lecture Note Ser.
  248, Cambridge Univ. Press, 1998.
-/

public section

open Real Set
open Real.OMinimalStructure (CellType)

namespace PaperLib.Real

/-! ### The Open Positive Unit Cube `(0, 1)^m` -/

/-- The open positive unit cube $(0, 1)^m \subseteq \mathbb{R}^m$ (`Fin m → ℝ`). -/
def posUnitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1

/-- Explicit set-product definition of `PaperLib.Real.posUnitCube`. -/
theorem posUnitCube_def (m : ℕ) :
    posUnitCube m = Set.pi Set.univ fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- Coordinatewise membership characterization for `PaperLib.Real.posUnitCube`. -/
@[grind =]
theorem mem_posUnitCube_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ posUnitCube m ↔ ∀ i : Fin m, 0 < x i ∧ x i < 1 := by
  simp only [posUnitCube, mem_pi, mem_univ, mem_Ioo, forall_const]

/-- The open unit cube `PaperLib.Real.posUnitCube m` is open in `Fin m → ℝ`. -/
theorem isOpen_posUnitCube (m : ℕ) : IsOpen (posUnitCube m) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

/-- The open unit cube `PaperLib.Real.posUnitCube m` is convex. -/
theorem convex_posUnitCube (m : ℕ) : Convex ℝ (posUnitCube m) :=
  convex_pi fun _ _ ↦ convex_Ioo 0 1

/-- The open unit cube `PaperLib.Real.posUnitCube m` is nonempty (it contains `1 / 2`). -/
theorem nonempty_posUnitCube (m : ℕ) : (posUnitCube m).Nonempty :=
  ⟨fun _ ↦ (1 / 2 : ℝ), mem_posUnitCube_iff.mpr fun _ ↦ by norm_num⟩

/-- The open unit cube `PaperLib.Real.posUnitCube m` is connected. -/
theorem isConnected_posUnitCube (m : ℕ) : IsConnected (posUnitCube m) :=
  ⟨nonempty_posUnitCube m, (convex_posUnitCube m).isPreconnected⟩

/-- The open unit cube `PaperLib.Real.posUnitCube 0` is `Set.univ`. -/
@[simp]
theorem posUnitCube_zero : posUnitCube 0 = Set.univ := by
  ext x; simp [mem_posUnitCube_iff]

/-- Every coordinate of a point in `PaperLib.Real.posUnitCube m` has absolute value strictly less
than `1`. -/
theorem abs_lt_one_of_mem_posUnitCube {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ posUnitCube m) (i : Fin m) :
    |x i| < 1 := by
  obtain ⟨h0, h1⟩ := (mem_posUnitCube_iff.mp hx) i
  rw [abs_of_pos h0]
  exact h1

/-- Every point in `PaperLib.Real.posUnitCube m` has sup norm at most `1`. -/
theorem norm_le_one_of_mem_posUnitCube {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ posUnitCube m) :
    ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ (abs_lt_one_of_mem_posUnitCube hx i).le

/-- The open unit cube `PaperLib.Real.posUnitCube m` is definable in every o-minimal structure `D`.
-/
theorem OMinimalStructure.isDefinable_posUnitCube (D : OMinimalStructure) (m : ℕ) :
    D.IsDefinable (posUnitCube m) :=
  (Real.OMinimalStructure.IsSmoothCell.isSmoothCell_box D 0
    (a := fun _ : Fin m ↦ (0 : ℝ)) (b := fun _ : Fin m ↦ (1 : ℝ)) fun _ ↦ zero_lt_one).isDefinable

/-! ### Smooth Bounded Parameterizations on `(0, 1)^m` -/

/-- A map $\phi : (0, 1)^m \to \mathbb{R}^n$ is a **$C^r$-bounded parameterization** with bound
$M$ (`PaperLib.Real.IsSmoothBoundedParam r M φ`) if $\phi$ is $C^r$ on
`PaperLib.Real.posUnitCube m` and every coordinate's $j$-th iterated Fréchet derivative
($0 \le j \le r$) has operator norm at most $M$ at every point of `PaperLib.Real.posUnitCube m`. -/
def IsSmoothBoundedParam (r : ℕ) (M : ℝ) {m n : ℕ} (φ : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ (r : WithTop ℕ∞) φ (posUnitCube m) ∧
    ∀ j ≤ r, ∀ x ∈ posUnitCube m, ∀ i : Fin n, ‖iteratedFDeriv ℝ j (fun t ↦ φ t i) x‖ ≤ M

/-- Explicit unfolding of `PaperLib.Real.IsSmoothBoundedParam`. -/
theorem isSmoothBoundedParam_def (r : ℕ) (M : ℝ) {m n : ℕ} (φ : (Fin m → ℝ) → (Fin n → ℝ)) :
    IsSmoothBoundedParam r M φ =
      (ContDiffOn ℝ (r : WithTop ℕ∞) φ (posUnitCube m) ∧
        ∀ j ≤ r, ∀ x ∈ posUnitCube m, ∀ i : Fin n,
          ‖iteratedFDeriv ℝ j (fun t ↦ φ t i) x‖ ≤ M) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Real.IsSmoothBoundedParam`. -/
@[grind =]
theorem isSmoothBoundedParam_iff {r : ℕ} {M : ℝ} {m n : ℕ} {φ : (Fin m → ℝ) → (Fin n → ℝ)} :
    IsSmoothBoundedParam r M φ ↔
      ContDiffOn ℝ (r : WithTop ℕ∞) φ (posUnitCube m) ∧
        ∀ j ≤ r, ∀ x ∈ posUnitCube m, ∀ i : Fin n,
          ‖iteratedFDeriv ℝ j (fun t ↦ φ t i) x‖ ≤ M := by
  rfl

/-- Monotonicity of `PaperLib.Real.IsSmoothBoundedParam` in the regularity order `r`. -/
theorem IsSmoothBoundedParam.of_le {r₁ r₂ : ℕ} {M : ℝ} {m n : ℕ} {φ : (Fin m → ℝ) → (Fin n → ℝ)}
    (h : IsSmoothBoundedParam r₂ M φ) (hle : r₁ ≤ r₂) : IsSmoothBoundedParam r₁ M φ :=
  ⟨h.1.of_le (by exact_mod_cast hle), fun j hj ↦ h.2 j (hj.trans hle)⟩

/-- Monotonicity of `PaperLib.Real.IsSmoothBoundedParam` in the derivative bound `M`. -/
theorem IsSmoothBoundedParam.mono_bound {r : ℕ} {M₁ M₂ : ℝ} {m n : ℕ}
    {φ : (Fin m → ℝ) → (Fin n → ℝ)} (h : IsSmoothBoundedParam r M₁ φ) (hM : M₁ ≤ M₂) :
    IsSmoothBoundedParam r M₂ φ :=
  ⟨h.1, fun j hj x hx i ↦ (h.2 j hj x hx i).trans hM⟩

/-- Every constant map `fun _ ↦ c` with `‖c‖ ≤ M` is a $C^r$-bounded parameterization for every
`r : ℕ`. -/
theorem IsSmoothBoundedParam.const {r : ℕ} {M : ℝ} (hM : 0 ≤ M) {m n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, |c i| ≤ M) :
    IsSmoothBoundedParam r M (fun _ : Fin m → ℝ ↦ c) := by
  refine ⟨contDiffOn_const, fun j _ x _ i ↦ ?_⟩
  cases j with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp] using hc i
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply,
      ContinuousMultilinearMap.opNorm_zero]
    exact hM

/-- Precomposing a $C^r$-bounded parameterization $\psi : (0, 1)^d \to \mathbb{R}^n$ with a
coordinate projection $\pi_\sigma : (0, 1)^m \to (0, 1)^d$ preserves `IsSmoothBoundedParam r M`. -/
theorem IsSmoothBoundedParam.comp_proj {r : ℕ} {M : ℝ} {m d n : ℕ} (σ : Fin d → Fin m)
    {ψ : (Fin d → ℝ) → (Fin n → ℝ)} (hψ : IsSmoothBoundedParam r M ψ) :
    IsSmoothBoundedParam r M (fun t : Fin m → ℝ ↦ ψ (fun k ↦ t (σ k))) := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) (σ k)
  have hL_maps : Set.MapsTo L (posUnitCube m) (posUnitCube d) := fun t ht ↦
    mem_posUnitCube_iff.mpr fun k ↦ (mem_posUnitCube_iff.mp ht) (σ k)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr fun k ↦ norm_le_pi_norm t (σ k)
  refine ⟨hψ.1.comp L.contDiff.contDiffOn hL_maps, fun j hj x hx i ↦ ?_⟩
  have hopen_d : IsOpen (posUnitCube d) := isOpen_posUnitCube d
  have hopen_pre : IsOpen (L ⁻¹' posUnitCube d) := hopen_d.preimage L.continuous
  have hdiff : ContDiffOn ℝ (r : WithTop ℕ∞) (fun u ↦ ψ u i) (posUnitCube d) :=
    contDiffOn_pi.mp hψ.1 i
  have hcomp :
      iteratedFDerivWithin ℝ j ((fun u ↦ ψ u i) ∘ L) (L ⁻¹' posUnitCube d) x =
        (iteratedFDerivWithin ℝ j (fun u ↦ ψ u i) (posUnitCube d) (L x)).compContinuousLinearMap
          (fun _ ↦ L) :=
    L.iteratedFDerivWithin_comp_right hdiff hopen_d.uniqueDiffOn hopen_pre.uniqueDiffOn
      (hL_maps hx) (by exact_mod_cast hj)
  rw [show (fun t : Fin m → ℝ ↦ ψ (fun k ↦ t (σ k)) i) = ((fun u ↦ ψ u i) ∘ L) from rfl,
    ← iteratedFDerivWithin_of_isOpen j hopen_pre (hL_maps hx), hcomp,
    iteratedFDerivWithin_of_isOpen j hopen_d (hL_maps hx)]
  calc
    ‖(iteratedFDeriv ℝ j (fun u ↦ ψ u i) (L x)).compContinuousLinearMap (fun _ ↦ L)‖
        ≤ ‖iteratedFDeriv ℝ j (fun u ↦ ψ u i) (L x)‖ * ∏ _ : Fin j, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j (fun u ↦ ψ u i) (L x)‖ * 1 := by
          gcongr
          simpa using pow_le_one₀ (norm_nonneg L) hL_norm
    _ ≤ M := by
          rw [mul_one]
          exact hψ.2 j hj (L x) (hL_maps hx) i

/-- Non-degenerate witness: the identity map on `posUnitCube 2` is a `C^3`-bounded parameterization
with bound `1` and non-constant image. -/
theorem exists_nontrivial_isSmoothBoundedParam :
    ∃ φ : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      IsSmoothBoundedParam 3 1 φ ∧ Set.MapsTo φ (posUnitCube 2) (posUnitCube 2) ∧
        φ (fun _ ↦ 1 / 4) ≠ φ (fun _ ↦ 3 / 4) := by
  refine ⟨fun t ↦ t, ?_, mapsTo_id _, ?_⟩
  · refine ⟨contDiffOn_id, fun j hj x hx i ↦ ?_⟩
    let P : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hP : (fun t : Fin 2 → ℝ ↦ t i) = P := rfl
    rcases j with _ | _ | k
    · simpa [iteratedFDeriv_zero_eq_comp] using (abs_lt_one_of_mem_posUnitCube hx i).le
    · rw [hP, norm_iteratedFDeriv_one, P.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
        simpa [P] using norm_le_pi_norm t i
    · have hconst : fderiv ℝ (fun t : Fin 2 → ℝ ↦ t i) = fun _ ↦ P := by
        ext y v; simp [hP, P.fderiv]
      rw [iteratedFDeriv_succ_eq_comp_right, hconst,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Function.comp_apply, Pi.zero_apply,
        LinearIsometryEquiv.norm_map, ContinuousMultilinearMap.opNorm_zero]
      exact zero_le_one
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

/-! ### Definable Families, Fiber Dimension, and Uniform Reparameterization -/

namespace OMinimalStructure

/-- A definable family $X \subseteq \mathbb{R}^{p + n}$ has **fiber dimension at most $m$** in
`D` if for every parameter $w \in \mathbb{R}^p$, every $C^0$ `D`-cell $C \subseteq X_w$ has cell
dimension $\tau.\mathrm{dim} \le m$. -/
def HasFiberDimLe (D : OMinimalStructure) (m : ℕ) {p n : ℕ} (X : Set (Fin (p + n) → ℝ)) : Prop :=
  ∀ (w : Fin p → ℝ) (τ : CellType n) (C : Set (Fin n → ℝ)),
    D.IsSmoothCell 0 τ C → C ⊆ {y : Fin n → ℝ | Fin.append w y ∈ X} → τ.dim ≤ m

/-- Unfolding equality for `PaperLib.Real.OMinimalStructure.HasFiberDimLe`. -/
theorem hasFiberDimLe_def (D : OMinimalStructure) (m : ℕ) {p n : ℕ} (X : Set (Fin (p + n) → ℝ)) :
    HasFiberDimLe D m X =
      ∀ (w : Fin p → ℝ) (τ : CellType n) (C : Set (Fin n → ℝ)),
        D.IsSmoothCell 0 τ C → C ⊆ {y : Fin n → ℝ | Fin.append w y ∈ X} → τ.dim ≤ m := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Real.OMinimalStructure.HasFiberDimLe`. -/
@[grind =]
theorem hasFiberDimLe_iff {D : OMinimalStructure} {m p n : ℕ} {X : Set (Fin (p + n) → ℝ)} :
    HasFiberDimLe D m X ↔
      ∀ (w : Fin p → ℝ) (τ : CellType n) (C : Set (Fin n → ℝ)),
        D.IsSmoothCell 0 τ C → C ⊆ {y : Fin n → ℝ | Fin.append w y ∈ X} → τ.dim ≤ m := by
  rfl

/-- Monotonicity of `HasFiberDimLe` in the set $X$. -/
theorem HasFiberDimLe.mono {D : OMinimalStructure} {m p n : ℕ} {X Y : Set (Fin (p + n) → ℝ)}
    (hY : HasFiberDimLe D m Y) (hXY : X ⊆ Y) : HasFiberDimLe D m X :=
  fun w τ C hC hCX ↦ hY w τ C hC (hCX.trans fun _ hy ↦ hXY hy)

/-- Monotonicity of `HasFiberDimLe` in the dimension bound $m$. -/
theorem HasFiberDimLe.mono_dim {D : OMinimalStructure} {m₁ m₂ p n : ℕ}
    {X : Set (Fin (p + n) → ℝ)} (h : HasFiberDimLe D m₁ X) (hm : m₁ ≤ m₂) :
    HasFiberDimLe D m₂ X :=
  fun w τ C hC hCX ↦ (h w τ C hC hCX).trans hm

/-- Every definable family $X \subseteq \mathbb{R}^{p + n}$ automatically has fiber dimension at
most the ambient fiber dimension $n$. -/
theorem hasFiberDimLe_ambient (D : OMinimalStructure) {p n : ℕ} (X : Set (Fin (p + n) → ℝ)) :
    HasFiberDimLe D n X :=
  fun _ τ _ _ _ ↦ τ.dim_le

/-- A definable family $X \subseteq \mathbb{R}^{p + n}$ admits a **uniform definable $C^r$
$m$-reparameterization** in `D` if there exist finitely many `D`-definable parameter domains
$P_j \subseteq \mathbb{R}^p$ and `D`-definable maps $\Phi_j : P_j \times (0, 1)^m \to \mathbb{R}^n$
such that for every $w \in \mathbb{R}^p$, each active slice $\Phi_j(w, \cdot)$ is $C^r$-bounded
with bound $1$ mapping $(0, 1)^m$ into $X_w$, and the active images cover $X_w$. -/
def HasUniformReparameterization (D : OMinimalStructure) (r m : ℕ) {p n : ℕ}
    (X : Set (Fin (p + n) → ℝ)) : Prop :=
  ∃ (K : ℕ) (P : Fin K → Set (Fin p → ℝ)) (Φ : Fin K → (Fin (p + m) → ℝ) → (Fin n → ℝ)),
    (∀ j : Fin K, D.IsDefinable (P j)) ∧
    (∀ j : Fin K, D.IsDefinableMap
      {z : Fin (p + m) → ℝ |
        (fun a : Fin p ↦ z (Fin.castAdd m a)) ∈ P j ∧
          (fun b : Fin m ↦ z (Fin.natAdd p b)) ∈ posUnitCube m} (Φ j)) ∧
    (∀ (j : Fin K) (w : Fin p → ℝ), w ∈ P j →
      IsSmoothBoundedParam r 1 (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) ∧
        Set.MapsTo (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) (posUnitCube m)
          {y : Fin n → ℝ | Fin.append w y ∈ X}) ∧
    (∀ w : Fin p → ℝ,
      {y : Fin n → ℝ | Fin.append w y ∈ X} ⊆
        ⋃ (j : Fin K) (_ : w ∈ P j), (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) '' posUnitCube m)

/-- Unfolding equality for `PaperLib.Real.OMinimalStructure.HasUniformReparameterization`. -/
theorem hasUniformReparameterization_def (D : OMinimalStructure) (r m : ℕ) {p n : ℕ}
    (X : Set (Fin (p + n) → ℝ)) :
    HasUniformReparameterization D r m X =
      ∃ (K : ℕ) (P : Fin K → Set (Fin p → ℝ)) (Φ : Fin K → (Fin (p + m) → ℝ) → (Fin n → ℝ)),
        (∀ j : Fin K, D.IsDefinable (P j)) ∧
        (∀ j : Fin K, D.IsDefinableMap
          {z : Fin (p + m) → ℝ |
            (fun a : Fin p ↦ z (Fin.castAdd m a)) ∈ P j ∧
              (fun b : Fin m ↦ z (Fin.natAdd p b)) ∈ posUnitCube m} (Φ j)) ∧
        (∀ (j : Fin K) (w : Fin p → ℝ), w ∈ P j →
          IsSmoothBoundedParam r 1 (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) ∧
            Set.MapsTo (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) (posUnitCube m)
              {y : Fin n → ℝ | Fin.append w y ∈ X}) ∧
        (∀ w : Fin p → ℝ,
          {y : Fin n → ℝ | Fin.append w y ∈ X} ⊆
            ⋃ (j : Fin K) (_ : w ∈ P j),
              (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) '' posUnitCube m) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Real.OMinimalStructure.HasUniformReparameterization`. -/
@[grind =]
theorem hasUniformReparameterization_iff {D : OMinimalStructure} {r m p n : ℕ}
    {X : Set (Fin (p + n) → ℝ)} :
    HasUniformReparameterization D r m X ↔
      ∃ (K : ℕ) (P : Fin K → Set (Fin p → ℝ)) (Φ : Fin K → (Fin (p + m) → ℝ) → (Fin n → ℝ)),
        (∀ j : Fin K, D.IsDefinable (P j)) ∧
        (∀ j : Fin K, D.IsDefinableMap
          {z : Fin (p + m) → ℝ |
            (fun a : Fin p ↦ z (Fin.castAdd m a)) ∈ P j ∧
              (fun b : Fin m ↦ z (Fin.natAdd p b)) ∈ posUnitCube m} (Φ j)) ∧
        (∀ (j : Fin K) (w : Fin p → ℝ), w ∈ P j →
          IsSmoothBoundedParam r 1 (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) ∧
            Set.MapsTo (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) (posUnitCube m)
              {y : Fin n → ℝ | Fin.append w y ∈ X}) ∧
        (∀ w : Fin p → ℝ,
          {y : Fin n → ℝ | Fin.append w y ∈ X} ⊆
            ⋃ (j : Fin K) (_ : w ∈ P j),
              (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) '' posUnitCube m) := by
  rfl

/-! ### Regular Nash Blocks and Definable Block Families -/

/-- A subset $B \subseteq \mathbb{R}^n$ is a **`D`-definable regular Nash block of dimension $b$**
(`PaperLib.Real.OMinimalStructure.IsRegularBlock D b B`) if $B$ is `D`-definable, connected, and
equals the graph image $\psi(U)$ of a locally Nash map $\psi : U \to \mathbb{R}^n$ over an open
connected nonempty `D`-definable subset $U \subseteq \mathbb{R}^b$ along an injective coordinate
embedding $\sigma : \mathrm{Fin}\, b \hookrightarrow \mathrm{Fin}\, n$ satisfying
$\psi(u) \circ \sigma = u$ for all $u \in U$. For $b = 0$, this characterizes singletons
$\{x\} \subseteq \mathbb{R}^n$. -/
def IsRegularBlock (D : OMinimalStructure) {n : ℕ} (b : ℕ) (B : Set (Fin n → ℝ)) : Prop :=
  D.IsDefinable B ∧ IsConnected B ∧
    ∃ (σ : Fin b ↪ Fin n) (U : Set (Fin b → ℝ)) (ψ : (Fin b → ℝ) → (Fin n → ℝ)),
      IsOpen U ∧ IsConnected U ∧ D.IsDefinable U ∧
      (∀ u ∈ U, (ψ u) ∘ σ = u) ∧
      (∀ u ∈ U, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ ψ v i) u) ∧
      B = ψ '' U

/-- Unfolding equality for `PaperLib.Real.OMinimalStructure.IsRegularBlock`. -/
theorem isRegularBlock_def (D : OMinimalStructure) {n : ℕ} (b : ℕ) (B : Set (Fin n → ℝ)) :
    IsRegularBlock D b B =
      (D.IsDefinable B ∧ IsConnected B ∧
        ∃ (σ : Fin b ↪ Fin n) (U : Set (Fin b → ℝ)) (ψ : (Fin b → ℝ) → (Fin n → ℝ)),
          IsOpen U ∧ IsConnected U ∧ D.IsDefinable U ∧
          (∀ u ∈ U, (ψ u) ∘ σ = u) ∧
          (∀ u ∈ U, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ ψ v i) u) ∧
          B = ψ '' U) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Real.OMinimalStructure.IsRegularBlock`. -/
@[grind =]
theorem isRegularBlock_iff {D : OMinimalStructure} {n b : ℕ} {B : Set (Fin n → ℝ)} :
    IsRegularBlock D b B ↔
      D.IsDefinable B ∧ IsConnected B ∧
        ∃ (σ : Fin b ↪ Fin n) (U : Set (Fin b → ℝ)) (ψ : (Fin b → ℝ) → (Fin n → ℝ)),
          IsOpen U ∧ IsConnected U ∧ D.IsDefinable U ∧
          (∀ u ∈ U, (ψ u) ∘ σ = u) ∧
          (∀ u ∈ U, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ ψ v i) u) ∧
          B = ψ '' U := by
  rfl

/-- Every singleton `{x} ⊆ ℝ^n` is a `0`-dimensional regular Nash block in every o-minimal
structure `D`. -/
theorem isRegularBlock_singleton (D : OMinimalStructure) {n : ℕ} (x : Fin n → ℝ) :
    IsRegularBlock D 0 ({x} : Set (Fin n → ℝ)) := by
  have hdef : D.IsDefinable ({x} : Set (Fin n → ℝ)) := by
    have heq : ({x} : Set (Fin n → ℝ)) = ⋂ i : Fin n, {y : Fin n → ℝ | y i = x i} := by
      ext y; simp [funext_iff]
    rw [heq]
    clear heq
    have hfin : ∀ k : ℕ, ∀ g : Fin k → Set (Fin n → ℝ),
        (∀ i, D.IsDefinable (g i)) → D.IsDefinable (⋂ i, g i) := by
      intro k
      induction k with
      | zero => intro _ _; exact (Real.OMinimalStructure.IsDefinable.univ D n).of_eq (by ext; simp)
      | succ k ih =>
        intro g hg
        exact ((hg 0).inter (ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ))).of_eq (by
          ext y
          simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (y ∈ g ·)).symm)
    refine hfin n _ fun i ↦ ?_
    exact ((Real.OMinimalStructure.IsDefinable.coord_le_const D i (x i)).inter
      (Real.OMinimalStructure.IsDefinable.const_le_coord D (x i) i)).of_eq
      (by ext y; simp [le_antisymm_iff])
  refine ⟨hdef, isConnected_singleton, Function.Embedding.ofIsEmpty, Set.univ, fun _ ↦ x,
    isOpen_univ, isConnected_univ, Real.OMinimalStructure.IsDefinable.univ D 0,
    fun u _ ↦ Subsingleton.elim _ _, fun u _ i ↦ TauCeti.isNashAt_const (x i), ?_⟩
  ext y
  simp [eq_comm]

/-- Every connected open `D`-definable subset $U \subseteq \mathbb{R}^n$ is an $n$-dimensional
regular Nash block in `D`. -/
theorem isRegularBlock_of_isOpen_isConnected {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    (hdef : D.IsDefinable U) (hopen : IsOpen U) (hconn : IsConnected U) :
    IsRegularBlock D n U := by
  refine ⟨hdef, hconn, Function.Embedding.refl _, U, id, hopen, hconn, hdef,
    fun _ _ ↦ rfl, fun _ _ i ↦ TauCeti.isNashAt_apply i, (image_id U).symm⟩

/-- Every positive-dimensional regular Nash block $B \subseteq X$ is contained in
`Real.algebraicPart X`. -/
theorem IsRegularBlock.subset_algebraicPart {D : OMinimalStructure} {n b : ℕ} (hb : 1 ≤ b)
    {B X : Set (Fin n → ℝ)} (hB : IsRegularBlock D b B) (hBX : B ⊆ X) :
    B ⊆ Real.algebraicPart X := by
  obtain ⟨_, _, σ, U, ψ, hUo, _, _, hσ, hNash, rfl⟩ := hB
  rintro _ ⟨u, huU, rfl⟩
  obtain ⟨_, V, hVo, huV, hψ_sa⟩ :=
    (TauCeti.forall_isNashAt_apply_iff_exists_isSemialgebraicOn (g := ψ) (x := u)).mp (hNash u huU)
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hUo.inter hVo) u ⟨huU, huV⟩
  let cube : Set (Fin b → ℝ) := Set.pi Set.univ fun k ↦ Set.Ioo (u k - r / 2) (u k + r / 2)
  have hcube_sub_ball : cube ⊆ Metric.ball u r := by
    intro v hv
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro k
    obtain ⟨h1, h2⟩ := (mem_pi.mp hv k (mem_univ k))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcube_sub_U : cube ⊆ U := fun v hv ↦ (hball (hcube_sub_ball hv)).1
  have hcube_sub_V : cube ⊆ V := fun v hv ↦ (hball (hcube_sub_ball hv)).2
  have hu_mem_cube : u ∈ cube := fun k _ ↦ ⟨by linarith, by linarith⟩
  have hcube_conn : IsConnected cube :=
    ⟨⟨u, hu_mem_cube⟩, (convex_pi fun _ _ ↦ convex_Ioo _ _).isPreconnected⟩
  have hcube_sa : TauCeti.IsSemialgebraic cube := by
    have hdef_sa : Real.semialgebraicOMinimalStructure.IsDefinable cube :=
      (Real.OMinimalStructure.IsSmoothCell.isSmoothCell_box Real.semialgebraicOMinimalStructure 0
        (a := fun k ↦ u k - r / 2) (b := fun k ↦ u k + r / 2) fun _ ↦ by linarith).isDefinable
    exact Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp hdef_sa
  have hψ_cont : ContinuousOn ψ cube :=
    fun v hv ↦ ((TauCeti.forall_isNashAt_apply_iff_exists_isSemialgebraicOn.mp
      (hNash v (hcube_sub_U hv))).1.continuousAt).continuousWithinAt
  have himg_conn : IsConnected (ψ '' cube) := hcube_conn.image ψ hψ_cont
  have himg_sa : TauCeti.IsSemialgebraic (ψ '' cube) :=
    (hψ_sa.mono hcube_sa hcube_sub_V).isSemialgebraic_image
  have himg_sub : ψ '' cube ⊆ X := (image_mono hcube_sub_U).trans hBX
  have himg_nontriv : (ψ '' cube).Nontrivial := by
    let k0 : Fin b := ⟨0, hb⟩
    let v : Fin b → ℝ := Function.update u k0 (u k0 + r / 4)
    have hv_mem : v ∈ cube := by
      intro k _
      by_cases hk : k = k0
      · subst hk; simp [v]; constructor <;> linarith
      · simp [v, hk]; linarith
    refine ⟨ψ u, mem_image_of_mem ψ hu_mem_cube, ψ v, mem_image_of_mem ψ hv_mem, fun heq ↦ ?_⟩
    have hcomp := congrArg (fun z : Fin n → ℝ ↦ (z ∘ σ) k0) heq
    rw [hσ u huU, hσ v (hcube_sub_U hv_mem)] at hcomp
    simp [v] at hcomp
    linarith
  have himg_inf : (ψ '' cube).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨x, hx, y, hy, hxy⟩ := himg_nontriv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hci : IsConnected ((fun z : Fin n → ℝ ↦ z i) '' (ψ '' cube)) :=
      himg_conn.image _ (continuous_apply i).continuousOn
    have hsub : Ioo (min (x i) (y i)) (max (x i) (y i)) ⊆
        (fun z : Fin n → ℝ ↦ z i) '' (ψ '' cube) := by
      refine Ioo_subset_Icc_self.trans (hci.isPreconnected.Icc_subset ?_ ?_)
      · rcases min_choice (x i) (y i) with h | h <;> rw [h]
        · exact mem_image_of_mem _ hx
        · exact mem_image_of_mem _ hy
      · rcases max_choice (x i) (y i) with h | h <;> rw [h]
        · exact mem_image_of_mem _ hx
        · exact mem_image_of_mem _ hy
    exact (Ioo_infinite (min_lt_max.mpr hi)) ((hfin.image _).subset hsub)
  exact Real.subset_algebraicPart_of_isConnected_isSemialgebraic himg_sub himg_conn himg_sa
    (himg_sa.infinite_iff_one_le_semialgebraicDim.mp himg_inf) (mem_image_of_mem ψ hu_mem_cube)

/-- A `D`-definable set $W \subseteq \mathbb{R}^{(p + q) + n}$ is a **definable block family of
dimension $b$** over parameter space $\mathbb{R}^{p + q}$ if every nonempty fiber
$W_{w, u} \subseteq \mathbb{R}^n$ is a `D`-definable regular Nash block of dimension $b$. -/
def IsDefinableBlockFamily (D : OMinimalStructure) {p q n : ℕ} (b : ℕ)
    (W : Set (Fin ((p + q) + n) → ℝ)) : Prop :=
  D.IsDefinable W ∧
    ∀ (w : Fin p → ℝ) (u : Fin q → ℝ),
      let B : Set (Fin n → ℝ) := {y | Fin.append (Fin.append w u) y ∈ W}
      B.Nonempty → IsRegularBlock D b B

/-- Unfolding equality for `PaperLib.Real.OMinimalStructure.IsDefinableBlockFamily`. -/
theorem isDefinableBlockFamily_def (D : OMinimalStructure) {p q n : ℕ} (b : ℕ)
    (W : Set (Fin ((p + q) + n) → ℝ)) :
    IsDefinableBlockFamily D b W =
      (D.IsDefinable W ∧
        ∀ (w : Fin p → ℝ) (u : Fin q → ℝ),
          let B : Set (Fin n → ℝ) := {y | Fin.append (Fin.append w u) y ∈ W}
          B.Nonempty → IsRegularBlock D b B) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Real.OMinimalStructure.IsDefinableBlockFamily`. -/
@[grind =]
theorem isDefinableBlockFamily_iff {D : OMinimalStructure} {p q n b : ℕ}
    {W : Set (Fin ((p + q) + n) → ℝ)} :
    IsDefinableBlockFamily D b W ↔
      D.IsDefinable W ∧
        ∀ (w : Fin p → ℝ) (u : Fin q → ℝ),
          ({y : Fin n → ℝ | Fin.append (Fin.append w u) y ∈ W}).Nonempty →
            IsRegularBlock D b {y : Fin n → ℝ | Fin.append (Fin.append w u) y ∈ W} := by
  rfl

/-- Non-degenerate witness: `posUnitCube 2` is a `2`-dimensional regular Nash block in every
o-minimal structure `D`. -/
theorem exists_nontrivial_isRegularBlock (D : OMinimalStructure) :
    IsRegularBlock D 2 (posUnitCube 2) :=
  isRegularBlock_of_isOpen_isConnected (isDefinable_posUnitCube D 2)
    (isOpen_posUnitCube 2) (isConnected_posUnitCube 2)

end OMinimalStructure

end PaperLib.Real
