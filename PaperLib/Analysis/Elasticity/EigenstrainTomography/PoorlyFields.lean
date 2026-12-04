module

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.WalpoleProjector

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Killing, Conformal Killing, and Poorly Vector Fields

Reusable differential-geometric vector-field classes and Lie-bracket commutator theory on
finite-dimensional Euclidean spaces, built on `PaperLib.Analysis.Elasticity.BiotPoroelasticity`
and `PaperLib.Analysis.Elasticity.WalpoleProjector`:

1. **Vector field classes**: `Elasticity.IsKillingFieldOn` (vanishing symmetric gradient),
   `Elasticity.IsConformalKillingFieldOn` (vanishing deviatoric symmetric gradient), and
   `Elasticity.IsPoorlyFieldOn` (vanishing off-diagonal symmetric gradient entries), together with
   their inclusion hierarchy (`IsKillingFieldOn.isConformalKillingFieldOn`,
   `IsConformalKillingFieldOn.isPoorlyFieldOn`) and real linear subspace closure of poorly vector
   fields on open domains.
2. **Lie bracket closure and off-diagonal commutator defect**: `Elasticity.vectorLieBracket`,
   Lie-algebra closure for $C^2$ Killing fields (`Elasticity.IsKillingFieldOn.lieBracket`) and
   $C^2$ conformal Killing fields (`Elasticity.IsConformalKillingFieldOn.lieBracket`), the exact
   off-diagonal commutator defect `Elasticity.symmGrad_vectorLieBracket_offdiag`, and closure for
   gradient-diagonal poorly fields (`Elasticity.IsPoorlyFieldOn.lieBracket_of_gradMatrix_diag`).
3. **Concrete `Fin 3` witnesses and separations**:
   `Elasticity.killingRotation3_isKillingFieldOn`,
   `Elasticity.conformalScaling3_isConformalKillingFieldOn_not_isKillingFieldOn`,
   `Elasticity.gradientDiagonalPoorly_lieBracket_witness`, and
   `Elasticity.poorly_lieBracket_not_poorly_witness`.

## Main declarations

- `Elasticity.IsKillingFieldOn`, `Elasticity.IsConformalKillingFieldOn`,
  `Elasticity.IsPoorlyFieldOn`, `Elasticity.IsKillingFieldOn.isConformalKillingFieldOn`,
  `Elasticity.IsConformalKillingFieldOn.isPoorlyFieldOn`, `Elasticity.IsPoorlyFieldOn.zero`,
  `Elasticity.IsPoorlyFieldOn.add`, `Elasticity.IsPoorlyFieldOn.neg`,
  `Elasticity.IsPoorlyFieldOn.sub`, `Elasticity.IsPoorlyFieldOn.smul`.
- `Elasticity.vectorLieBracket`, `Elasticity.vectorLieBracket_apply`,
  `Elasticity.contDiffOn_vectorLieBracket`, `Elasticity.IsKillingFieldOn.lieBracket`,
  `Elasticity.IsConformalKillingFieldOn.lieBracket`,
  `Elasticity.symmGrad_vectorLieBracket_offdiag`,
  `Elasticity.IsPoorlyFieldOn.lieBracket_of_gradMatrix_diag`.
- `Elasticity.killingRotation3_isKillingFieldOn`,
  `Elasticity.conformalScaling3_isConformalKillingFieldOn_not_isKillingFieldOn`,
  `Elasticity.gradientDiagonalPoorly_lieBracket_witness`,
  `Elasticity.poorly_lieBracket_not_poorly_witness`.
-/

@[expose] public section

noncomputable section

namespace Elasticity

open Matrix PaperLib.Analysis.PDE Set
open scoped Topology

section VectorFieldClasses

variable {d : ℕ}

private lemma symmGrad_add_at {X u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hX : DifferentiableAt ℝ X x) (hu : DifferentiableAt ℝ u x) :
    symmGrad (fun y ↦ X y + u y) x = symmGrad X x + symmGrad u x := by
  ext i j
  have hXi : DifferentiableAt ℝ (fun y ↦ X y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hX
  have hXj : DifferentiableAt ℝ (fun y ↦ X y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hX
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have huj : DifferentiableAt ℝ (fun y ↦ u y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hu
  simp only [symmGrad_apply, Matrix.add_apply, PiLp.add_apply]
  rw [partialDeriv_add j hXi hui, partialDeriv_add i hXj huj]; ring

/-- A vector field $X$ is a Killing field on $\Omega$ if $X \in C^1(\Omega; \mathbb{R}^d)$ and
its symmetric gradient $\varepsilon(X)$ vanishes identically on $\Omega$. -/
def IsKillingFieldOn (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, symmGrad X x = 0

theorem isKillingFieldOn_def (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsKillingFieldOn X Ω = (ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, symmGrad X x = 0) := rfl

@[simp, grind =] theorem isKillingFieldOn_iff
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsKillingFieldOn X Ω ↔ ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, symmGrad X x = 0 := Iff.rfl

theorem IsKillingFieldOn.contDiffOn {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsKillingFieldOn X Ω) :
    ContDiffOn ℝ 1 X Ω := h.1

theorem IsKillingFieldOn.symmGrad_eq_zero
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsKillingFieldOn X Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : symmGrad X x = 0 := h.2 x hx

/-- A vector field $X$ is a conformal Killing field on $\Omega$ if
$X \in C^1(\Omega; \mathbb{R}^d)$ and $\mathrm{dev}(\varepsilon(X))$ vanishes on $\Omega$. -/
def IsConformalKillingFieldOn (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, deviatoric (symmGrad X x) = 0

theorem isConformalKillingFieldOn_def (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : IsConformalKillingFieldOn X Ω =
      (ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, deviatoric (symmGrad X x) = 0) := rfl

@[simp, grind =] theorem isConformalKillingFieldOn_iff
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} : IsConformalKillingFieldOn X Ω ↔
      ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, deviatoric (symmGrad X x) = 0 := Iff.rfl

theorem IsConformalKillingFieldOn.contDiffOn
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsConformalKillingFieldOn X Ω) :
    ContDiffOn ℝ 1 X Ω := h.1

theorem IsConformalKillingFieldOn.deviatoric_symmGrad_eq_zero
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsConformalKillingFieldOn X Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : deviatoric (symmGrad X x) = 0 := h.2 x hx

/-- A vector field $X$ is a poorly vector field on $\Omega$ if $X \in C^1(\Omega; \mathbb{R}^d)$
and $\varepsilon(X)(x)_{ij} = 0$ for all $x \in \Omega$ and $i < j$. -/
def IsPoorlyFieldOn (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, ∀ i j : Fin d, i < j → symmGrad X x i j = 0

theorem isPoorlyFieldOn_def (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : IsPoorlyFieldOn X Ω =
      (ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, ∀ i j : Fin d, i < j → symmGrad X x i j = 0) := rfl

@[simp, grind =] theorem isPoorlyFieldOn_iff
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} : IsPoorlyFieldOn X Ω ↔
      ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, ∀ i j : Fin d, i < j → symmGrad X x i j = 0 := Iff.rfl

theorem IsPoorlyFieldOn.contDiffOn {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsPoorlyFieldOn X Ω) : ContDiffOn ℝ 1 X Ω := h.1

theorem IsPoorlyFieldOn.symmGrad_eq_zero_of_lt
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsPoorlyFieldOn X Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {i j : Fin d} (hij : i < j) :
    symmGrad X x i j = 0 := h.2 x hx i j hij

theorem IsPoorlyFieldOn.symmGrad_eq_zero_of_ne
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsPoorlyFieldOn X Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {i j : Fin d} (hij : i ≠ j) :
    symmGrad X x i j = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.symmGrad_eq_zero_of_lt hx hlt
  · rw [← (isSymm_symmGrad X x).apply i j]; exact h.symmGrad_eq_zero_of_lt hx hgt

theorem IsKillingFieldOn.isConformalKillingFieldOn
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsKillingFieldOn X Ω) :
    IsConformalKillingFieldOn X Ω :=
  ⟨h.contDiffOn, fun _ hx ↦ by rw [h.symmGrad_eq_zero hx, deviatoric_zero]⟩

theorem IsConformalKillingFieldOn.isPoorlyFieldOn
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsConformalKillingFieldOn X Ω) :
    IsPoorlyFieldOn X Ω := by
  refine ⟨h.contDiffOn, fun _ hx i j hij ↦ ?_⟩
  have hdev := congrFun (congrFun (h.deviatoric_symmGrad_eq_zero hx) i) j
  rw [deviatoric_apply, Matrix.one_apply_ne hij.ne, mul_zero, sub_zero,
    Matrix.zero_apply] at hdev
  exact hdev

theorem IsPoorlyFieldOn.zero (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsPoorlyFieldOn (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) Ω :=
  ⟨contDiffOn_const, fun _ _ i j _ ↦ by simp [symmGrad_apply]⟩

theorem IsPoorlyFieldOn.add {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hX : IsPoorlyFieldOn X Ω) (hY : IsPoorlyFieldOn Y Ω) :
    IsPoorlyFieldOn (fun y ↦ X y + Y y) Ω := by
  refine ⟨hX.contDiffOn.add hY.contDiffOn, fun x hx i j hij ↦ ?_⟩
  rw [symmGrad_add_at ((hX.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hY.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero),
    Matrix.add_apply, hX.symmGrad_eq_zero_of_lt hx hij, hY.symmGrad_eq_zero_of_lt hx hij,
    add_zero]

theorem IsPoorlyFieldOn.neg {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hX : IsPoorlyFieldOn X Ω) :
    IsPoorlyFieldOn (fun y ↦ -X y) Ω := by
  refine ⟨hX.contDiffOn.neg, fun x hx i j hij ↦ ?_⟩
  have h0 := hX.symmGrad_eq_zero_of_lt hx hij
  have hneg : ∀ k : Fin d, (fun y ↦ (-X y) k) = fun y ↦ -(X y k) := fun _ ↦ rfl
  simp only [symmGrad_apply] at h0 ⊢
  rw [hneg i, hneg j, partialDeriv_neg, partialDeriv_neg]
  linarith

theorem IsPoorlyFieldOn.sub {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hX : IsPoorlyFieldOn X Ω) (hY : IsPoorlyFieldOn Y Ω) :
    IsPoorlyFieldOn (fun y ↦ X y - Y y) Ω := by
  simpa only [sub_eq_add_neg] using hX.add hΩ hY.neg

theorem IsPoorlyFieldOn.smul (c : ℝ) {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hX : IsPoorlyFieldOn X Ω) :
    IsPoorlyFieldOn (fun y ↦ c • X y) Ω := by
  refine ⟨hX.contDiffOn.const_smul c, fun x hx i j hij ↦ ?_⟩
  have hd := (hX.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hXi : DifferentiableAt ℝ (fun y ↦ X y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hd
  have hXj : DifferentiableAt ℝ (fun y ↦ X y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hd
  have h0 := hX.symmGrad_eq_zero_of_lt hx hij
  have hi : (fun y ↦ (c • X y) i) = fun y ↦ c • X y i := rfl
  have hj : (fun y ↦ (c • X y) j) = fun y ↦ c • X y j := rfl
  simp only [symmGrad_apply] at h0 ⊢
  rw [hi, hj, partialDeriv_const_smul j c hXi, partialDeriv_const_smul i c hXj, smul_eq_mul,
    smul_eq_mul]
  calc 1 / 2 * (c * partialDeriv j (fun y ↦ X y i) x + c * partialDeriv i (fun y ↦ X y j) x)
      = c * (1 / 2 * (partialDeriv j (fun y ↦ X y i) x +
          partialDeriv i (fun y ↦ X y j) x)) := by ring
    _ = 0 := by rw [h0, mul_zero]

end VectorFieldClasses

section LieBracket

variable {d : ℕ}

private lemma partialDeriv_eq_zero_of_eventuallyEq_zero
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hf : f =ᶠ[𝓝 x] 0)
    (i : Fin d) : partialDeriv i f x = 0 := by
  rw [partialDeriv_congr_nhds i hf]; simp

/-- Lie bracket $[X, Y](x) = D Y(x)(X(x)) - D X(x)(Y(x))$ of vector fields on
$\mathbb{R}^d$. -/
def vectorLieBracket (X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem vectorLieBracket_def (X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vectorLieBracket X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := rfl

@[simp, grind =] theorem vectorLieBracket_self
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    vectorLieBracket X X x = 0 := by simp [vectorLieBracket_def]

theorem vectorLieBracket_antisymm (X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : vectorLieBracket Y X x = -vectorLieBracket X Y x := by
  simp [vectorLieBracket_def, neg_sub]

theorem vectorLieBracket_apply {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (k : Fin d) : vectorLieBracket X Y x k =
      ∑ m : Fin d, (X x m * partialDeriv m (fun y ↦ Y y k) x -
        Y x m * partialDeriv m (fun y ↦ X y k) x) := by
  have fderiv_coord : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hZ : DifferentiableAt ℝ Z x) (v : EuclideanSpace ℝ (Fin d)),
      (fderiv ℝ Z x v) k = ∑ m : Fin d, v m * partialDeriv m (fun y ↦ Z y k) x := by
    intro Z hZ v
    have hv : v = ∑ m : Fin d, v m • EuclideanSpace.single m (1 : ℝ) := by
      apply WithLp.ofLp_injective 2; ext m; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    have hproj : ((EuclideanSpace.proj (𝕜 := ℝ) k)
        (∑ m : Fin d, v m • fderiv ℝ Z x (EuclideanSpace.single m 1))) =
        ∑ m : Fin d, v m * ((fderiv ℝ Z x (EuclideanSpace.single m 1)) k) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    change ((EuclideanSpace.proj (𝕜 := ℝ) k)
      (∑ m : Fin d, fderiv ℝ Z x (v m • EuclideanSpace.single m 1))) = _
    simp_rw [map_smul]; rw [hproj]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change v m * (partialDeriv m Z x) k = v m * partialDeriv m (fun y ↦ Z y k) x
    rw [partialDeriv_proj m k hZ]
  rw [vectorLieBracket_def, PiLp.sub_apply, fderiv_coord hY (X x), fderiv_coord hX (Y x),
    Finset.sum_sub_distrib]

theorem contDiffOn_vectorLieBracket {n m : WithTop ℕ∞}
    {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hm : m + 1 ≤ n)
    (hX : ContDiffOn ℝ n X Ω) (hY : ContDiffOn ℝ n Y Ω) :
    ContDiffOn ℝ m (vectorLieBracket X Y) Ω := by
  have hXd : ContDiffOn ℝ m (fderiv ℝ X) Ω := fun _ hx ↦
    ((hX.contDiffAt (hΩ.mem_nhds hx)).fderiv_right hm).contDiffWithinAt
  have hYd : ContDiffOn ℝ m (fderiv ℝ Y) Ω := fun _ hx ↦
    ((hY.contDiffAt (hΩ.mem_nhds hx)).fderiv_right hm).contDiffWithinAt
  exact (hYd.clm_apply (hX.of_le (le_trans le_self_add hm))).sub
    (hXd.clm_apply (hY.of_le (le_trans le_self_add hm)))

private lemma partialDeriv_vectorLieBracket_apply
    {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hX : ContDiffAt ℝ 2 X x) (hY : ContDiffAt ℝ 2 Y x)
    (j k : Fin d) : partialDeriv j (fun y ↦ vectorLieBracket X Y y k) x = ∑ m : Fin d,
      (partialDeriv j (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y k) x +
        X x m * partialDeriv j (partialDeriv m (fun y ↦ Y y k)) x -
      partialDeriv j (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y k) x -
        Y x m * partialDeriv j (partialDeriv m (fun y ↦ X y k)) x) := by
  let term : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun m y ↦
    X y m * partialDeriv m (fun z ↦ Y z k) y - Y y m * partialDeriv m (fun z ↦ X z k) y
  have hcoord : (fun y ↦ vectorLieBracket X Y y k) =ᶠ[𝓝 x] fun y ↦ ∑ m : Fin d, term m y := by
    filter_upwards [(hX.eventually (by simp)).and (hY.eventually (by simp))] with y hy
    exact vectorLieBracket_apply (hy.1.differentiableAt (by norm_num))
      (hy.2.differentiableAt (by norm_num)) k
  have hXc : ∀ m, ContDiffAt ℝ 2 (fun y ↦ X y m) x := fun m ↦
    (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.comp x hX
  have hYc : ∀ m, ContDiffAt ℝ 2 (fun y ↦ Y y m) x := fun m ↦
    (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.comp x hY
  have hdX := fun m ↦ (hXc m).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdY := fun m ↦ (hYc m).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hddX := fun m r ↦
    (ContDiffAt.partialDeriv (hXc r) (m := 1) (by norm_num) m).differentiableAt one_ne_zero
  have hddY := fun m r ↦
    (ContDiffAt.partialDeriv (hYc r) (m := 1) (by norm_num) m).differentiableAt one_ne_zero
  have hm1 : ∀ m, DifferentiableAt ℝ (fun y ↦ X y m * partialDeriv m (fun z ↦ Y z k) y) x :=
    fun m ↦ (hdX m).mul (hddY m k)
  have hm2 : ∀ m, DifferentiableAt ℝ (fun y ↦ Y y m * partialDeriv m (fun z ↦ X z k) y) x :=
    fun m ↦ (hdY m).mul (hddX m k)
  rw [partialDeriv_congr_nhds j hcoord]
  dsimp only [term]
  rw [partialDeriv_sum Finset.univ j fun m _ ↦ (hm1 m).fun_sub (hm2 m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [partialDeriv_sub j (hm1 m) (hm2 m), partialDeriv_fun_mul j (hdX m) (hddY m k),
    partialDeriv_fun_mul j (hdY m) (hddX m k)]; ring

private lemma two_mul_symmGrad_partialDeriv
    {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hZ : ContDiffAt ℝ 2 Z x) (i j m : Fin d) :
    2 * partialDeriv m (fun y ↦ symmGrad Z y i j) x =
      partialDeriv j (partialDeriv m (fun y ↦ Z y i)) x +
        partialDeriv i (partialDeriv m (fun y ↦ Z y j)) x := by
  have hZc : ∀ k, ContDiffAt ℝ 2 (fun y ↦ Z y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hZ
  have hdd : ∀ a b, DifferentiableAt ℝ (partialDeriv a (fun y ↦ Z y b)) x := fun a b ↦
    (ContDiffAt.partialDeriv (hZc b) (m := 1) (by norm_num) a).differentiableAt one_ne_zero
  have hfun : (fun y ↦ symmGrad Z y i j) =
      fun y ↦ (1 / 2 : ℝ) • (partialDeriv j (fun z ↦ Z z i) y +
        partialDeriv i (fun z ↦ Z z j) y) := funext fun y ↦ by simp [symmGrad_apply]
  rw [hfun, partialDeriv_const_smul m _ ((hdd j i).fun_add (hdd i j)),
    partialDeriv_add m (hdd j i) (hdd i j), smul_eq_mul,
    partialDeriv_comm (hZc i) m j, partialDeriv_comm (hZc j) m i]; ring

private lemma two_mul_symmGrad_vectorLieBracket
    {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hX : ContDiffAt ℝ 2 X x) (hY : ContDiffAt ℝ 2 Y x)
    (i j : Fin d) : 2 * symmGrad (vectorLieBracket X Y) x i j = ∑ m : Fin d,
      (2 * X x m * partialDeriv m (fun y ↦ symmGrad Y y i j) x -
        2 * Y x m * partialDeriv m (fun y ↦ symmGrad X y i j) x +
        (partialDeriv j (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y i) x +
          partialDeriv i (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y j) x -
          partialDeriv j (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y i) x -
          partialDeriv i (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y j) x)) := by
  rw [symmGrad_apply, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 from by norm_num, one_mul,
    partialDeriv_vectorLieBracket_apply hX hY j i,
    partialDeriv_vectorLieBracket_apply hX hY i j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hXeq : 2 * Y x m * partialDeriv m (fun y ↦ symmGrad X y i j) x =
      Y x m * (2 * partialDeriv m (fun y ↦ symmGrad X y i j) x) := by ring
  have hYeq : 2 * X x m * partialDeriv m (fun y ↦ symmGrad Y y i j) x =
      X x m * (2 * partialDeriv m (fun y ↦ symmGrad Y y i j) x) := by ring
  rw [hXeq, hYeq, two_mul_symmGrad_partialDeriv hX, two_mul_symmGrad_partialDeriv hY]; ring

/-- On an open set $\Omega$, the Lie bracket of two $C^2$ Killing fields is a Killing field. -/
theorem IsKillingFieldOn.lieBracket {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hX : IsKillingFieldOn X Ω) (hY : IsKillingFieldOn Y Ω)
    (hX2 : ContDiffOn ℝ 2 X Ω) (hY2 : ContDiffOn ℝ 2 Y Ω) :
    IsKillingFieldOn (vectorLieBracket X Y) Ω := by
  refine ⟨contDiffOn_vectorLieBracket hΩ (by norm_num) hX2 hY2, fun x hx ↦ ?_⟩
  have hskew : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsKillingFieldOn Z Ω →
      ∀ a b, partialDeriv a (fun z ↦ Z z b) x = -partialDeriv b (fun z ↦ Z z a) x := by
    intro Z hZ a b
    have h0 := congrFun (congrFun (hZ.symmGrad_eq_zero hx) a) b
    rw [symmGrad_apply, Matrix.zero_apply] at h0; linarith
  have hds : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsKillingFieldOn Z Ω →
      ∀ i j m, partialDeriv m (fun y ↦ symmGrad Z y i j) x = 0 := fun {Z} hZ i j m ↦
    partialDeriv_eq_zero_of_eventuallyEq_zero (by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [hZ.symmGrad_eq_zero hy, Matrix.zero_apply]; rfl) m
  ext i j
  have hsum0 : 2 * symmGrad (vectorLieBracket X Y) x i j = 0 := by
    rw [two_mul_symmGrad_vectorLieBracket (hX2.contDiffAt (hΩ.mem_nhds hx))
      (hY2.contDiffAt (hΩ.mem_nhds hx)) i j]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [hds hX i j m, hds hY i j m, hskew hX j m, hskew hX i m, hskew hY m i, hskew hY m j]
    ring
  rw [Matrix.zero_apply]; linarith

private lemma sum_one_mul_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) :
    ∑ m : ι, (1 : Matrix ι ι ℝ) a m * f m = f a := by
  rw [Finset.sum_eq_single a]; · simp
  · intro m _ hm; simp [Matrix.one_apply_ne (Ne.symm hm)]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sum_mul_one_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) :
    ∑ m : ι, (1 : Matrix ι ι ℝ) m a * f m = f a := by
  rw [Finset.sum_eq_single a]; · simp
  · intro m _ hm; simp [Matrix.one_apply_ne hm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- On an open set $\Omega$, the Lie bracket of two $C^2$ conformal Killing fields is a conformal
Killing field. -/
theorem IsConformalKillingFieldOn.lieBracket
    {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hX : IsConformalKillingFieldOn X Ω) (hY : IsConformalKillingFieldOn Y Ω)
    (hX2 : ContDiffOn ℝ 2 X Ω) (hY2 : ContDiffOn ℝ 2 Y Ω) :
    IsConformalKillingFieldOn (vectorLieBracket X Y) Ω := by
  refine ⟨contDiffOn_vectorLieBracket hΩ (by norm_num) hX2 hY2, fun x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (d : ℝ)⁻¹ * spatialDiv X y
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (d : ℝ)⁻¹ * spatialDiv Y y
    have hsymm : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        IsConformalKillingFieldOn Z Ω → ∀ y ∈ Ω, ∀ a b : Fin d,
        symmGrad Z y a b =
          ((d : ℝ)⁻¹ * spatialDiv Z y) * (1 : Matrix (Fin d) (Fin d) ℝ) a b :=
      fun hZ y hy a b ↦ by
        have hdev := congrFun (congrFun (hZ.deviatoric_symmGrad_eq_zero hy) a) b
        rw [deviatoric_apply, Fintype.card_fin, trace_symmGrad, Matrix.zero_apply,
          sub_eq_zero] at hdev; exact hdev
    have hXc := hX2.contDiffAt (hΩ.mem_nhds hx)
    have hYc := hY2.contDiffAt (hΩ.mem_nhds hx)
    let c : ℝ := ∑ m : Fin d, (X x m * partialDeriv m ψ x - Y x m * partialDeriv m φ x)
    have hscalar : symmGrad (vectorLieBracket X Y) x = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      have hdivDiff : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
          ContDiffAt ℝ 2 Z x → DifferentiableAt ℝ (fun y ↦ (d : ℝ)⁻¹ * spatialDiv Z y) x :=
        fun hZc ↦ (contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦
          ContDiffAt.partialDeriv
            ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hZc)
            (m := 1) (by norm_num) k)).differentiableAt one_ne_zero
      have hds : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
          IsConformalKillingFieldOn Z Ω → ContDiffAt ℝ 2 Z x → ∀ m,
          partialDeriv m (fun y ↦ symmGrad Z y i j) x =
            partialDeriv m (fun y ↦ (d : ℝ)⁻¹ * spatialDiv Z y) x *
              (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun {Z} hZ hZc m ↦ by
        have hev : (fun y ↦ symmGrad Z y i j) =ᶠ[𝓝 x]
            fun y ↦ ((1 : Matrix (Fin d) (Fin d) ℝ) i j) •
              ((d : ℝ)⁻¹ * spatialDiv Z y) := by
          filter_upwards [hΩ.mem_nhds hx] with y hy
          rw [hsymm hZ y hy i j, smul_eq_mul, mul_comm]
        rw [partialDeriv_congr_nhds m hev, partialDeriv_const_smul m _ (hdivDiff hZc),
          smul_eq_mul, mul_comm]
      have hrelX : ∀ a b, partialDeriv a (fun y ↦ X y b) x =
          2 * φ x * (1 : Matrix (Fin d) (Fin d) ℝ) a b - partialDeriv b (fun y ↦ X y a) x :=
        fun a b ↦ by have h0 := hsymm hX x hx a b; rw [symmGrad_apply] at h0; linarith
      have hrelY : ∀ a b, partialDeriv a (fun y ↦ Y y b) x =
          2 * ψ x * (1 : Matrix (Fin d) (Fin d) ℝ) a b - partialDeriv b (fun y ↦ Y y a) x :=
        fun a b ↦ by have h0 := hsymm hY x hx a b; rw [symmGrad_apply] at h0; linarith
      have hfirst : ∑ m : Fin d,
          (partialDeriv j (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y i) x +
            partialDeriv i (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y j) x -
            partialDeriv j (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y i) x -
            partialDeriv i (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y j) x) = 0 := by
        have hterm : ∀ m : Fin d,
            partialDeriv j (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y i) x +
              partialDeriv i (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y j) x -
              partialDeriv j (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y i) x -
              partialDeriv i (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y j) x =
            4 * φ x * ψ x * ((1 : Matrix (Fin d) (Fin d) ℝ) j m *
              (1 : Matrix (Fin d) (Fin d) ℝ) m i +
              (1 : Matrix (Fin d) (Fin d) ℝ) i m * (1 : Matrix (Fin d) (Fin d) ℝ) m j) -
            2 * φ x * ((1 : Matrix (Fin d) (Fin d) ℝ) j m * partialDeriv i (fun y ↦ Y y m) x +
              (1 : Matrix (Fin d) (Fin d) ℝ) i m * partialDeriv j (fun y ↦ Y y m) x) -
            2 * ψ x * ((1 : Matrix (Fin d) (Fin d) ℝ) m i * partialDeriv m (fun y ↦ X y j) x +
              (1 : Matrix (Fin d) (Fin d) ℝ) m j * partialDeriv m (fun y ↦ X y i) x) :=
          fun m ↦ by rw [hrelX j m, hrelX i m, hrelY m i, hrelY m j]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hs1 : ∑ m : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) j m *
            (1 : Matrix (Fin d) (Fin d) ℝ) m i +
            (1 : Matrix (Fin d) (Fin d) ℝ) i m * (1 : Matrix (Fin d) (Fin d) ℝ) m j) =
            2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
          rw [Finset.sum_add_distrib, sum_one_mul_fn j _, sum_one_mul_fn i _,
            isSymm_one.apply j i]
          ring
        have hs2 : ∑ m : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) j m *
            partialDeriv i (fun y ↦ Y y m) x +
            (1 : Matrix (Fin d) (Fin d) ℝ) i m * partialDeriv j (fun y ↦ Y y m) x) =
            2 * ψ x * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
          rw [Finset.sum_add_distrib, sum_one_mul_fn j _, sum_one_mul_fn i _]
          have hsym := hsymm hY x hx i j; rw [symmGrad_apply] at hsym; linarith
        have hs3 : ∑ m : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) m i *
            partialDeriv m (fun y ↦ X y j) x +
            (1 : Matrix (Fin d) (Fin d) ℝ) m j * partialDeriv m (fun y ↦ X y i) x) =
            2 * φ x * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
          rw [Finset.sum_add_distrib, sum_mul_one_fn i _, sum_mul_one_fn j _]
          have hsym := hsymm hX x hx i j; rw [symmGrad_apply] at hsym; linarith
        rw [hs1, hs2, hs3]; ring
      have hsplit : 2 * symmGrad (vectorLieBracket X Y) x i j =
          (∑ m : Fin d, (2 * X x m * partialDeriv m (fun y ↦ symmGrad Y y i j) x -
            2 * Y x m * partialDeriv m (fun y ↦ symmGrad X y i j) x)) +
          ∑ m : Fin d, (partialDeriv j (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y i) x +
            partialDeriv i (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y j) x -
            partialDeriv j (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y i) x -
            partialDeriv i (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y j) x) := by
        rw [two_mul_symmGrad_vectorLieBracket hXc hYc i j, ← Finset.sum_add_distrib]
      rw [hfirst, add_zero] at hsplit
      have hsec : ∑ m : Fin d, (2 * X x m * partialDeriv m (fun y ↦ symmGrad Y y i j) x -
          2 * Y x m * partialDeriv m (fun y ↦ symmGrad X y i j) x) =
          2 * (c * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
        simp only [c, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [hds hX hXc m, hds hY hYc m]; ring
      rw [hsec] at hsplit; change _ = c * (1 : Matrix (Fin d) (Fin d) ℝ) i j; linarith
    rw [hscalar, deviatoric_smul, deviatoric_one, smul_zero]

/-- **Exact off-diagonal commutator defect formula for $C^2$ poorly vector fields** ($i \neq j$).
-/
theorem symmGrad_vectorLieBracket_offdiag
    {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hX : IsPoorlyFieldOn X Ω) (hY : IsPoorlyFieldOn Y Ω)
    (hX2 : ContDiffOn ℝ 2 X Ω) (hY2 : ContDiffOn ℝ 2 Y Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {i j : Fin d} (hij : i ≠ j) :
    2 * symmGrad (vectorLieBracket X Y) x i j =
      2 * ((partialDeriv i (fun y ↦ X y i) x - partialDeriv j (fun y ↦ X y j) x) *
          partialDeriv i (fun y ↦ Y y j) x -
        (partialDeriv i (fun y ↦ Y y i) x - partialDeriv j (fun y ↦ Y y j) x) *
          partialDeriv i (fun y ↦ X y j) x) := by
  have hds : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPoorlyFieldOn Z Ω →
      ∀ m, partialDeriv m (fun y ↦ symmGrad Z y i j) x = 0 := fun {Z} hZ m ↦
    partialDeriv_eq_zero_of_eventuallyEq_zero (by
      filter_upwards [hΩ.mem_nhds hx] with y hy; exact hZ.symmGrad_eq_zero_of_ne hy hij) m
  have hskew : ∀ {Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPoorlyFieldOn Z Ω →
      ∀ a b, a ≠ b → partialDeriv a (fun y ↦ Z y b) x = -partialDeriv b (fun y ↦ Z y a) x := by
    intro Z hZ a b hab
    have h0 := hZ.symmGrad_eq_zero_of_ne hx hab; rw [symmGrad_apply] at h0; linarith
  rw [two_mul_symmGrad_vectorLieBracket (hX2.contDiffAt (hΩ.mem_nhds hx))
    (hY2.contDiffAt (hΩ.mem_nhds hx)) i j]
  simp_rw [hds hX, hds hY, mul_zero, sub_zero, zero_add]
  let F : Fin d → ℝ := fun m ↦
    partialDeriv j (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y i) x +
      partialDeriv i (fun y ↦ X y m) x * partialDeriv m (fun y ↦ Y y j) x -
      partialDeriv j (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y i) x -
      partialDeriv i (fun y ↦ Y y m) x * partialDeriv m (fun y ↦ X y j) x
  have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, F m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      simp only [F, hskew hX j m (Ne.symm hm.1), hskew hX i m (Ne.symm hm.2.1),
        hskew hY m i hm.2.1, hskew hY m j hm.1]; ring
  have hsum : ∑ m : Fin d, F m = F i + F j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      hrest, add_zero]
  change ∑ m : Fin d, F m = _; rw [hsum]
  simp only [F, hskew hX j i hij.symm, hskew hY j i hij.symm]; ring

/-- On an open set $\Omega$, if two $C^2$ poorly vector fields have diagonal Jacobian matrices
($\partial_i X_j = \partial_i Y_j = 0$ for all $i \neq j$), then their Lie bracket is again a
poorly vector field on $\Omega$. -/
theorem IsPoorlyFieldOn.lieBracket_of_gradMatrix_diag
    {X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hX : IsPoorlyFieldOn X Ω) (hY : IsPoorlyFieldOn Y Ω)
    (hX2 : ContDiffOn ℝ 2 X Ω) (hY2 : ContDiffOn ℝ 2 Y Ω)
    (hX_diag : ∀ x ∈ Ω, ∀ i j : Fin d, i ≠ j → partialDeriv i (fun y ↦ X y j) x = 0)
    (hY_diag : ∀ x ∈ Ω, ∀ i j : Fin d, i ≠ j → partialDeriv i (fun y ↦ Y y j) x = 0) :
    IsPoorlyFieldOn (vectorLieBracket X Y) Ω := by
  refine ⟨contDiffOn_vectorLieBracket hΩ (by norm_num) hX2 hY2, fun x hx i j hij ↦ ?_⟩
  have h := symmGrad_vectorLieBracket_offdiag hΩ hX hY hX2 hY2 hx hij.ne
  rw [hX_diag x hx i j hij.ne, hY_diag x hx i j hij.ne] at h; linarith

end LieBracket

section Witnesses

private lemma partialDeriv_proj_fin3 (k i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x = if i = k then 1 else 0 := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) x := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [partialDeriv_apply, hproj.fderiv]; change Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) k = _
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

private lemma partialDeriv_proj_pow_fin3 (k : Fin 3) :
    ∀ n : ℕ, ∀ i : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 3),
      partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ (n + 1)) x =
        if i = k then ((n + 1 : ℕ) : ℝ) * (x k) ^ n else 0
  | 0, i, x => by simpa using partialDeriv_proj_fin3 k i x
  | n + 1, i, x => by
    have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
    have hdn : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ (n + 1)) x :=
      hd.pow (n + 1)
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ (n + 2)) =
        fun y ↦ y k * (y k) ^ (n + 1) from funext fun y ↦ by ring,
      partialDeriv_fun_mul i hd hdn, partialDeriv_proj_fin3,
      partialDeriv_proj_pow_fin3 k n i x]
    split_ifs <;> push_cast <;> ring

/-- Rigid-rotation Killing field witness on $\mathbb{R}^3$: $X(x) = (-x_1, x_0, 0)$. -/
theorem killingRotation3_isKillingFieldOn :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
    IsKillingFieldOn X Set.univ ∧ IsConformalKillingFieldOn X Set.univ ∧
      IsPoorlyFieldOn X Set.univ ∧ X ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hKill : IsKillingFieldOn (fun x ↦ L x) Set.univ := by
    refine ⟨L.contDiff.contDiffOn, fun x _ ↦ ?_⟩
    have hcoord : ∀ k i : Fin 3, partialDeriv i (fun y ↦ L y k) x =
        if k = 0 ∧ i = 1 then -1 else if k = 1 ∧ i = 0 then 1 else 0 := fun k i ↦ by
      fin_cases k <;> dsimp
      · rw [show (fun y ↦ L y 0) = fun y ↦ -(y 1) from rfl, partialDeriv_neg,
          partialDeriv_proj_fin3]; fin_cases i <;> norm_num
      · rw [show (fun y ↦ L y 1) = fun y ↦ y 0 from rfl, partialDeriv_proj_fin3]
        fin_cases i <;> norm_num
      · rw [show (fun y ↦ L y 2) = 0 from rfl, partialDeriv_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [symmGrad_apply, hcoord]
  refine ⟨hKill, hKill.isConformalKillingFieldOn,
    hKill.isConformalKillingFieldOn.isPoorlyFieldOn, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
    f (WithLp.toLp 2 ![1, 0, 0]) 1) h0
  simp at h1

/-- Conformal scaling witness on $\mathbb{R}^3$: $X(x) = x$ is conformal Killing yet not Killing.
-/
theorem conformalScaling3_isConformalKillingFieldOn_not_isKillingFieldOn :
    IsConformalKillingFieldOn (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        Set.univ ∧
      IsPoorlyFieldOn (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) Set.univ ∧
      ¬ IsKillingFieldOn (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) Set.univ := by
  have hsymm : ∀ x : EuclideanSpace ℝ (Fin 3),
      symmGrad (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 1 := fun x ↦ by
    ext i j
    rw [symmGrad_apply,
      show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (id y) i) = fun y ↦ y i from rfl,
      show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (id y) j) = fun y ↦ y j from rfl,
      partialDeriv_proj_fin3, partialDeriv_proj_fin3, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij, Ne.symm hij]
  have hConf : IsConformalKillingFieldOn
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) Set.univ :=
    ⟨contDiff_id.contDiffOn, fun x _ ↦ by rw [hsymm x, deviatoric_one]⟩
  refine ⟨hConf, hConf.isPoorlyFieldOn, fun hKill ↦ ?_⟩
  have h0 := congrFun (congrFun (hKill.symmGrad_eq_zero (mem_univ 0)) 0) 0
  rw [hsymm 0, Matrix.one_apply_eq, Matrix.zero_apply] at h0; exact one_ne_zero h0

/-- Gradient-diagonal poorly Lie bracket closure witness on $\mathbb{R}^3$. -/
theorem gradientDiagonalPoorly_lieBracket_witness :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, (x 1) ^ 2, (x 2) ^ 2]
    let Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![(x 0) ^ 3, (x 1) ^ 3, (x 2) ^ 3]
    IsPoorlyFieldOn X Set.univ ∧ IsPoorlyFieldOn Y Set.univ ∧
      IsPoorlyFieldOn (vectorLieBracket X Y) Set.univ ∧
      vectorLieBracket X Y (WithLp.toLp 2 ![1, 1, 1]) = WithLp.toLp 2 ![1, 1, 1] := by
  let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, (x 1) ^ 2, (x 2) ^ 2]
  let Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![(x 0) ^ 3, (x 1) ^ 3, (x 2) ^ 3]
  have hX_eq : X = fun x ↦ ∑ k : Fin 3, (x k) ^ 2 • EuclideanSpace.single k (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [X, Fin.sum_univ_three, EuclideanSpace.single]
  have hY_eq : Y = fun x ↦ ∑ k : Fin 3, (x k) ^ 3 • EuclideanSpace.single k (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [Y, Fin.sum_univ_three, EuclideanSpace.single]
  have hX_cd : ContDiff ℝ 2 X := by
    rw [hX_eq]
    exact ContDiff.sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.pow 2).smul contDiff_const
  have hY_cd : ContDiff ℝ 2 Y := by
    rw [hY_eq]
    exact ContDiff.sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.pow 3).smul contDiff_const
  have hXd : ∀ x i j, i ≠ j → partialDeriv i (fun y ↦ X y j) x = 0 := fun x i j hij ↦ by
    have hfun : (fun y ↦ X y j) = fun y ↦ (y j) ^ 2 := by funext y; fin_cases j <;> rfl
    rw [hfun, partialDeriv_proj_pow_fin3 j 1, ite_eq_right]; exact fun h ↦ absurd h hij
  have hYd : ∀ x i j, i ≠ j → partialDeriv i (fun y ↦ Y y j) x = 0 := fun x i j hij ↦ by
    have hfun : (fun y ↦ Y y j) = fun y ↦ (y j) ^ 3 := by funext y; fin_cases j <;> rfl
    rw [hfun, partialDeriv_proj_pow_fin3 j 2, ite_eq_right]; exact fun h ↦ absurd h hij
  have hXp : IsPoorlyFieldOn X Set.univ :=
    ⟨(hX_cd.of_le (by norm_num)).contDiffOn, fun x _ i j hij ↦ by
      rw [symmGrad_apply, hXd x j i hij.ne', hXd x i j hij.ne]; ring⟩
  have hYp : IsPoorlyFieldOn Y Set.univ :=
    ⟨(hY_cd.of_le (by norm_num)).contDiffOn, fun x _ i j hij ↦ by
      rw [symmGrad_apply, hYd x j i hij.ne', hYd x i j hij.ne]; ring⟩
  refine ⟨hXp, hYp, hXp.lieBracket_of_gradMatrix_diag isOpen_univ hYp hX_cd.contDiffOn
    hY_cd.contDiffOn (fun x _ ↦ hXd x) (fun x _ ↦ hYd x), ?_⟩
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  ext k; rw [vectorLieBracket_apply (hX_cd.differentiable (by norm_num) p)
    (hY_cd.differentiable (by norm_num) p) k]
  have hpX : ∀ m, partialDeriv m (fun y ↦ X y k) p = if m = k then 2 else 0 := fun m ↦ by
    have hfun : (fun y ↦ X y k) = fun y ↦ (y k) ^ 2 := by funext y; fin_cases k <;> rfl
    have hpk : p k = 1 := by fin_cases k <;> rfl
    rw [hfun, partialDeriv_proj_pow_fin3 k 1, hpk]; split_ifs <;> norm_num
  have hpY : ∀ m, partialDeriv m (fun y ↦ Y y k) p = if m = k then 3 else 0 := fun m ↦ by
    have hfun : (fun y ↦ Y y k) = fun y ↦ (y k) ^ 3 := by funext y; fin_cases k <;> rfl
    have hpk : p k = 1 := by fin_cases k <;> rfl
    rw [hfun, partialDeriv_proj_pow_fin3 k 2, hpk]; split_ifs <;> norm_num
  simp_rw [hpX, hpY]; fin_cases k <;> simp [X, Y, p] <;> norm_num

/-- Sharpness witness showing poorly vector fields are not closed under the Lie bracket. -/
theorem poorly_lieBracket_not_poorly_witness :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, 0, 0]
    let Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
    IsPoorlyFieldOn X Set.univ ∧ IsPoorlyFieldOn Y Set.univ ∧
      symmGrad (vectorLieBracket X Y) (WithLp.toLp 2 ![1, 0, 0]) 0 1 = 2 ∧
      ¬ IsPoorlyFieldOn (vectorLieBracket X Y) Set.univ := by
  let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, 0, 0]
  let Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
  have hX_eq : X = fun x ↦ (x 0) ^ 2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [X, EuclideanSpace.single]
  have hY_eq : Y = fun x ↦ (-x 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (x 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [Y, EuclideanSpace.single]
  have hX_cd : ContDiff ℝ 2 X := by
    rw [hX_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).smul contDiff_const
  have hY_cd : ContDiff ℝ 2 Y := by
    rw [hY_eq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg).smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.smul contDiff_const)
  have hXp : IsPoorlyFieldOn X Set.univ := by
    refine ⟨(hX_cd.of_le (by norm_num)).contDiffOn, fun x _ i j hij ↦ ?_⟩
    have hd : ∀ a b, a ≠ b → partialDeriv a (fun y ↦ X y b) x = 0 := fun a b hab ↦ by
      fin_cases b <;> dsimp
      · rw [show (fun y ↦ X y 0) = fun y ↦ (y 0) ^ 2 from rfl, partialDeriv_proj_pow_fin3 0 1,
          ite_eq_right]; exact fun h ↦ absurd h hab
      · rw [show (fun y ↦ X y 1) = 0 from rfl, partialDeriv_zero]
      · rw [show (fun y ↦ X y 2) = 0 from rfl, partialDeriv_zero]
    rw [symmGrad_apply, hd j i hij.ne', hd i j hij.ne]; ring
  have hYp : IsPoorlyFieldOn Y Set.univ := killingRotation3_isKillingFieldOn.2.2.1
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hdef := symmGrad_vectorLieBracket_offdiag isOpen_univ hXp hYp hX_cd.contDiffOn
    hY_cd.contDiffOn (mem_univ p) (by decide : (0 : Fin 3) ≠ 1)
  have hdX00 : partialDeriv 0 (fun y ↦ X y 0) p = 2 := by
    rw [show (fun y ↦ X y 0) = fun y ↦ (y 0) ^ 2 from rfl, partialDeriv_proj_pow_fin3 0 1]
    simp [p]
  have hdX11 : partialDeriv 1 (fun y ↦ X y 1) p = 0 := by
    rw [show (fun y ↦ X y 1) = 0 from rfl, partialDeriv_zero]
  have hdX01 : partialDeriv 0 (fun y ↦ X y 1) p = 0 := by
    rw [show (fun y ↦ X y 1) = 0 from rfl, partialDeriv_zero]
  have hdY00 : partialDeriv 0 (fun y ↦ Y y 0) p = 0 := by
    rw [show (fun y ↦ Y y 0) = fun y ↦ -(y 1) from rfl, partialDeriv_neg,
      partialDeriv_proj_fin3]; simp
  have hdY11 : partialDeriv 1 (fun y ↦ Y y 1) p = 0 := by
    rw [show (fun y ↦ Y y 1) = fun y ↦ y 0 from rfl, partialDeriv_proj_fin3]; simp
  have hdY01 : partialDeriv 0 (fun y ↦ Y y 1) p = 1 := by
    rw [show (fun y ↦ Y y 1) = fun y ↦ y 0 from rfl, partialDeriv_proj_fin3]; simp
  rw [hdX00, hdX11, hdX01, hdY00, hdY11, hdY01] at hdef
  have hval : symmGrad (vectorLieBracket X Y) p 0 1 = 2 := by linarith
  refine ⟨hXp, hYp, hval, fun hBad ↦ ?_⟩
  have h0 := hBad.symmGrad_eq_zero_of_lt (mem_univ p) (by decide : (0 : Fin 3) < 1)
  linarith

end Witnesses

end Elasticity

end
