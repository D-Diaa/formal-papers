/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Linarith

/-!
# Kontsevich Admissible Graphs and Upper Half-Plane Configuration Spaces

This module formalizes, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the combinatorial graph carriers and upper half-plane configuration-space geometry
underlying Kontsevich's deformation quantization formula:

1. **Kontsevich admissible graphs**: `PaperLib.Topology.KontsevichAdmissibleGraph n m`, encoding
   the connected, ordered-outgoing-star (multi-edge-permitting) variant of Kontsevich's
   admissible graphs on `n` aerial vertices (`Fin n`) and `m` boundary vertices (`Fin m`) with
   non-negative reduced configuration dimension `2 ≤ 2 * n + m`, edge count `edgeCount`,
   weight-dimensionality predicate `IsWeightDimensional` (`edgeCount = 2 * n + m - 2`), elementary
   star graphs `elementaryKontsevichGraph m` in `𝒢_{1, m}`, and emptiness of `𝒢_{0, m}` for all
   `m`.
2. **Upper half-plane scaling-translation group and configuration spaces**: the real
   orientation-preserving affine group `PaperLib.Topology.UpperHalfPlaneAffineGroup`
   (`z ↦ a * z + b` with `0 < a`), open configuration spaces
   `PaperLib.Topology.ConfUpperHalfPlane n m` and ordered boundary subspaces
   `PaperLib.Topology.OrderedBoundaryConfUpperHalfPlane n m`, and the sharp freeness equivalence
   `PaperLib.Topology.isFreeAction_confUpperHalfPlane_iff` proving that
   `UpperHalfPlaneAffineGroup` acts freely on `ConfUpperHalfPlane n m` if and only if
   `2 ≤ 2 * n + m`.
3. **Hyperbolic angle ratio and affine invariance**: `PaperLib.Topology.kontsevichAngleRatio p q =
   (q - p) / (q - star p)` for `p : ℍ` and `q : ℂ`, nonvanishing on the closed upper half-plane
   away from `p`, unit modulus on the real boundary `q.im = 0`, and exact invariance under
   `UpperHalfPlaneAffineGroup`.

## Main definitions

* `PaperLib.Topology.KontsevichAdmissibleGraph`,
  `PaperLib.Topology.KontsevichAdmissibleGraph.edgeCount`,
  `PaperLib.Topology.KontsevichAdmissibleGraph.IsWeightDimensional`,
  `PaperLib.Topology.elementaryKontsevichGraph`.
* `PaperLib.Topology.UpperHalfPlaneAffineGroup`,
  `PaperLib.Topology.ConfUpperHalfPlane`,
  `PaperLib.Topology.OrderedBoundaryConfUpperHalfPlane`,
  `PaperLib.Topology.stdOrderedBoundaryConfUpperHalfPlane`.
* `PaperLib.Topology.kontsevichAngleRatio`.

## Main results

* `PaperLib.Topology.isWeightDimensional_elementaryKontsevichGraph`,
  `PaperLib.Topology.isEmpty_kontsevichAdmissibleGraph_zero`: weight-dimensionality of elementary
  star graphs and emptiness of `𝒢_{0, m}`.
* `PaperLib.Topology.isFreeAction_confUpperHalfPlane_iff`: sharp freeness characterization
  `2 ≤ 2 * n + m` for the diagonal `UpperHalfPlaneAffineGroup`-action on `ConfUpperHalfPlane n m`.
* `PaperLib.Topology.kontsevichAngleRatio_ne_zero`,
  `PaperLib.Topology.norm_kontsevichAngleRatio_eq_one_of_im_eq_zero`,
  `PaperLib.Topology.kontsevichAngleRatio_smul`: nonvanishing on the closed upper half-plane,
  unit modulus along the real axis, and `UpperHalfPlaneAffineGroup`-invariance.

## References

* M. Kontsevich, *Deformation Quantization of Poisson Manifolds*, Lett. Math. Phys. **66** (2003),
  157–216, §6, doi:10.1023/B:MATH.0000027508.00421.bf.
* E. R. Fadell and S. Y. Husseini, *Geometry and Topology of Configuration Spaces*, Springer
  Monographs in Mathematics, Springer, Berlin, 2001, doi:10.1007/978-3-642-56446-8.

## Tags

Kontsevich graph, configuration space, upper half-plane, deformation quantization
-/

public section

open scoped UpperHalfPlane

namespace PaperLib.Topology

section AdmissibleGraphs

/-- A **Kontsevich admissible graph** in the connected, ordered-outgoing-star
(multi-edge-permitting) family `𝒢_{n, m}` has `n` aerial vertices (`Fin n`), `m` terrestrial
boundary vertices (`Fin m`), a finite ordered outgoing star `Fin (outDegree v)` at each aerial
vertex `v` without self-loops, undirected connectivity across all `n + m` vertices, and
non-negative reduced configuration dimension `2 ≤ 2 * n + m`. -/
structure KontsevichAdmissibleGraph (n m : ℕ) where
  /-- Number of outgoing oriented edges starting at aerial vertex `v`. -/
  outDegree : Fin n → ℕ
  /-- Endpoint in `Fin n ⊕ Fin m` of the `k`-th ordered outgoing edge from aerial vertex `v`. -/
  target : (v : Fin n) → Fin (outDegree v) → Fin n ⊕ Fin m
  /-- Dimensionality bound `2 ≤ 2 * n + m` ensuring a well-defined configuration space quotient. -/
  dim_nonneg : 2 ≤ 2 * n + m
  /-- Absence of short loops (edges starting and ending at the same aerial vertex). -/
  no_self_loop : ∀ (v : Fin n) (k : Fin (outDegree v)), target v k ≠ Sum.inl v
  /-- Undirected connectivity of the underlying graph on `Fin n ⊕ Fin m`. -/
  connected :
    ∀ u w : Fin n ⊕ Fin m,
      Relation.EqvGen
        (fun a b ↦ ∃ (v : Fin n) (k : Fin (outDegree v)), a = Sum.inl v ∧ b = target v k)
        u w

namespace KontsevichAdmissibleGraph

variable {n m : ℕ}

/-- Total number of oriented edges `∑ v, outDegree v` of an admissible graph. -/
def edgeCount (Γ : KontsevichAdmissibleGraph n m) : ℕ :=
  ∑ v : Fin n, Γ.outDegree v

/-- Definitional unfolding of `KontsevichAdmissibleGraph.edgeCount`. -/
theorem edgeCount_def (Γ : KontsevichAdmissibleGraph n m) :
    Γ.edgeCount = ∑ v : Fin n, Γ.outDegree v := by rfl

/-- An admissible graph in `𝒢_{n, m}` is **weight-dimensional** if its edge count matches the real
dimension `2 * n + m - 2` of the reduced upper half-plane configuration space `C_{n, m}`. -/
def IsWeightDimensional (Γ : KontsevichAdmissibleGraph n m) : Prop :=
  Γ.edgeCount = 2 * n + m - 2

/-- Characterization of `KontsevichAdmissibleGraph.IsWeightDimensional`. -/
@[simp, grind =]
theorem isWeightDimensional_iff {Γ : KontsevichAdmissibleGraph n m} :
    Γ.IsWeightDimensional ↔ Γ.edgeCount = 2 * n + m - 2 := by rfl

end KontsevichAdmissibleGraph

/-- The elementary star graph `Γ_m ∈ 𝒢_{1, m}` (`m : ℕ`) with a single aerial vertex `0 : Fin 1`
emitting one ordered arrow to each boundary vertex `0, …, m - 1`. -/
@[expose]
def elementaryKontsevichGraph (m : ℕ) : KontsevichAdmissibleGraph 1 m where
  outDegree _ := m
  target _ k := Sum.inr k
  dim_nonneg := by omega
  no_self_loop _ _ h := nomatch h
  connected u w := by
    have hub : ∀ x : Fin 1 ⊕ Fin m,
        Relation.EqvGen
          (fun a b : Fin 1 ⊕ Fin m ↦ ∃ (v : Fin 1) (k : Fin m), a = Sum.inl v ∧ b = Sum.inr k)
          (Sum.inl 0) x := by
      intro x
      cases x with
      | inl v =>
        fin_cases v
        exact Relation.EqvGen.refl _
      | inr k =>
        exact Relation.EqvGen.rel _ _ ⟨0, k, rfl, rfl⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hub u)) (hub w)

/-- Outgoing degree at the unique aerial vertex of `elementaryKontsevichGraph`. -/
@[simp, grind =]
theorem outDegree_elementaryKontsevichGraph (m : ℕ) (v : Fin 1) :
    (elementaryKontsevichGraph m).outDegree v = m := by rfl

/-- Outgoing target of the `k`-th edge from the aerial vertex of `elementaryKontsevichGraph`. -/
@[simp, grind =]
theorem target_elementaryKontsevichGraph (m : ℕ) (v : Fin 1) (k : Fin m) :
    (elementaryKontsevichGraph m).target v k = Sum.inr k := by rfl

/-- Total edge count of `elementaryKontsevichGraph m`. -/
@[simp, grind =]
theorem edgeCount_elementaryKontsevichGraph (m : ℕ) :
    (elementaryKontsevichGraph m).edgeCount = m := by
  simp [KontsevichAdmissibleGraph.edgeCount_def]

/-- Every elementary star graph `elementaryKontsevichGraph m` (`m : ℕ`) is weight-dimensional
(`m = 2 * 1 + m - 2`). -/
theorem isWeightDimensional_elementaryKontsevichGraph (m : ℕ) :
    (elementaryKontsevichGraph m).IsWeightDimensional := by
  rw [KontsevichAdmissibleGraph.isWeightDimensional_iff, edgeCount_elementaryKontsevichGraph]
  omega

/-- With zero aerial vertices (`n = 0`), no Kontsevich admissible graph exists for any `m : ℕ`:
for `m < 2` the dimension bound fails, while for `m ≥ 2` there are no edges to connect distinct
boundary vertices. -/
theorem isEmpty_kontsevichAdmissibleGraph_zero (m : ℕ) :
    IsEmpty (KontsevichAdmissibleGraph 0 m) := by
  refine ⟨fun Γ ↦ ?_⟩
  have hm2 : 2 ≤ m := by
    have hd := Γ.dim_nonneg
    omega
  have heq : ∀ x y : Fin 0 ⊕ Fin m,
      Relation.EqvGen
        (fun a b ↦ ∃ (v : Fin 0) (k : Fin (Γ.outDegree v)), a = Sum.inl v ∧ b = Γ.target v k)
        x y → x = y := by
    intro x y hxy
    induction hxy with
    | rel _ _ h =>
      rcases h with ⟨v, _⟩
      exact Fin.elim0 v
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h01 := heq (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩) (Γ.connected _ _)
  injection h01 with hk
  injection hk with h01'
  omega

end AdmissibleGraphs

section UpperHalfPlaneConfiguration

/-- The real orientation-preserving scaling-and-horizontal-translation group `G = ℝ_{>0} ⋉ ℝ`
acting on the upper half-plane `ℍ` and its real boundary `ℝ` via `z ↦ scale * z + shift`. -/
@[ext]
structure UpperHalfPlaneAffineGroup where
  /-- Positive real dilation factor `a > 0`. -/
  scale : ℝ
  /-- Positivity of `scale`. -/
  scale_pos : 0 < scale
  /-- Horizontal real translation `b ∈ ℝ`. -/
  shift : ℝ

namespace UpperHalfPlaneAffineGroup

/-- Identity element `(1, 0)` of `UpperHalfPlaneAffineGroup`. -/
instance instOne : One UpperHalfPlaneAffineGroup :=
  ⟨⟨1, zero_lt_one, 0⟩⟩

/-- Composition `(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, a₁ * b₂ + b₁)` in `UpperHalfPlaneAffineGroup`. -/
instance instMul : Mul UpperHalfPlaneAffineGroup :=
  ⟨fun g h ↦ ⟨g.scale * h.scale, mul_pos g.scale_pos h.scale_pos, g.scale * h.shift + g.shift⟩⟩

/-- Inverse `(a⁻¹, -a⁻¹ * b)` in `UpperHalfPlaneAffineGroup`. -/
noncomputable instance instInv : Inv UpperHalfPlaneAffineGroup :=
  ⟨fun g ↦ ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, -g.scale⁻¹ * g.shift⟩⟩

@[simp, grind =] theorem one_scale : (1 : UpperHalfPlaneAffineGroup).scale = 1 := by rfl

@[simp, grind =] theorem one_shift : (1 : UpperHalfPlaneAffineGroup).shift = 0 := by rfl

@[simp, grind =] theorem mul_scale (g h : UpperHalfPlaneAffineGroup) :
    (g * h).scale = g.scale * h.scale := by rfl

@[simp, grind =] theorem mul_shift (g h : UpperHalfPlaneAffineGroup) :
    (g * h).shift = g.scale * h.shift + g.shift := by rfl

@[simp, grind =] theorem inv_scale (g : UpperHalfPlaneAffineGroup) :
    g⁻¹.scale = g.scale⁻¹ := by rfl

@[simp, grind =] theorem inv_shift (g : UpperHalfPlaneAffineGroup) :
    g⁻¹.shift = -g.scale⁻¹ * g.shift := by rfl

/-- Group structure on `UpperHalfPlaneAffineGroup`. -/
noncomputable instance instGroup : Group UpperHalfPlaneAffineGroup where
  mul_assoc f g h := by
    ext
    · exact mul_assoc _ _ _
    · simp only [mul_shift, mul_scale]; ring
  one_mul g := by
    ext <;> simp
  mul_one g := by
    ext <;> simp
  inv_mul_cancel g := by
    have hne : g.scale ≠ 0 := g.scale_pos.ne'
    ext
    · exact inv_mul_cancel₀ hne
    · simp [mul_comm]

/-- Scalar action `g • z = scale * z + shift` of `UpperHalfPlaneAffineGroup` on `ℍ`. -/
noncomputable instance instSMulUpperHalfPlane : SMul UpperHalfPlaneAffineGroup ℍ where
  smul g z :=
    ⟨(g.scale : ℂ) * (z : ℂ) + (g.shift : ℂ), by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      exact mul_pos g.scale_pos z.coe_im_pos⟩

@[simp, grind =]
theorem coe_smul_upperHalfPlane (g : UpperHalfPlaneAffineGroup) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (g.scale : ℂ) * (z : ℂ) + (g.shift : ℂ) := by rfl

/-- Left `MulAction` of `UpperHalfPlaneAffineGroup` on `ℍ`. -/
noncomputable instance instMulActionUpperHalfPlane :
    MulAction UpperHalfPlaneAffineGroup ℍ where
  one_smul z := by
    ext
    simp
  mul_smul g h z := by
    ext
    simp only [coe_smul_upperHalfPlane, mul_scale, mul_shift, Complex.ofReal_mul,
      Complex.ofReal_add]
    ring

@[simp, grind =]
theorem re_smul_upperHalfPlane (g : UpperHalfPlaneAffineGroup) (z : ℍ) :
    (g • z).re = g.scale * z.re + g.shift := by
  rw [← UpperHalfPlane.coe_re, coe_smul_upperHalfPlane]
  simp

@[simp, grind =]
theorem im_smul_upperHalfPlane (g : UpperHalfPlaneAffineGroup) (z : ℍ) :
    (g • z).im = g.scale * z.im := by
  rw [← UpperHalfPlane.coe_im, coe_smul_upperHalfPlane]
  simp

/-- Left action `g • x = scale * x + shift` of `UpperHalfPlaneAffineGroup` on the real boundary
`ℝ`. -/
instance instMulActionReal : MulAction UpperHalfPlaneAffineGroup ℝ where
  smul g x := g.scale * x + g.shift
  one_smul x := by change (1 : ℝ) * x + 0 = x; ring
  mul_smul g h x := by
    change (g.scale * h.scale) * x + (g.scale * h.shift + g.shift) =
      g.scale * (h.scale * x + h.shift) + g.shift
    ring

@[simp, grind =]
theorem smul_real_apply (g : UpperHalfPlaneAffineGroup) (x : ℝ) :
    g • x = g.scale * x + g.shift := by rfl

end UpperHalfPlaneAffineGroup

/-- Kontsevich's open configuration space `Conf_{n, m}` of `n` pairwise distinct points in the open
upper half-plane `ℍ` and `m` pairwise distinct points on the real line `ℝ`. -/
@[ext]
structure ConfUpperHalfPlane (n m : ℕ) where
  /-- Aerial vertex positions in `ℍ`. -/
  aerial : Fin n → ℍ
  /-- Boundary vertex positions in `ℝ`. -/
  boundary : Fin m → ℝ
  /-- Pairwise distinctness of aerial points. -/
  aerial_injective : Function.Injective aerial
  /-- Pairwise distinctness of boundary points. -/
  boundary_injective : Function.Injective boundary

/-- Kontsevich's connected boundary-ordered open configuration space `Conf⁺_{n, m}`, where the
boundary points satisfy `boundary i < boundary j` for `i < j`. -/
@[ext]
structure OrderedBoundaryConfUpperHalfPlane (n m : ℕ) extends ConfUpperHalfPlane n m where
  /-- Strict monotonicity of the boundary coordinates `x_0 < … < x_{m - 1}`. -/
  boundary_strictMono : StrictMono boundary

/-- Standard canonical configuration `(i ↦ i + I, j ↦ j)` in
`OrderedBoundaryConfUpperHalfPlane n m`. -/
noncomputable def stdOrderedBoundaryConfUpperHalfPlane (n m : ℕ) :
    OrderedBoundaryConfUpperHalfPlane n m where
  aerial i := ⟨(i.val : ℂ) + Complex.I, by simp⟩
  boundary j := (j.val : ℝ)
  aerial_injective i₁ i₂ h := by
    have hre := congrArg UpperHalfPlane.re h
    simp only [UpperHalfPlane.mk_re, Complex.add_re, Complex.natCast_re, Complex.I_re,
      add_zero] at hre
    exact Fin.ext (Nat.cast_injective hre)
  boundary_injective j₁ j₂ h := Fin.ext (Nat.cast_injective h)
  boundary_strictMono _ _ hij := Nat.cast_lt.mpr hij

/-- Aerial coordinate of the standard canonical configuration
`stdOrderedBoundaryConfUpperHalfPlane`. -/
@[simp, grind =]
theorem stdOrderedBoundaryConfUpperHalfPlane_aerial (n m : ℕ) (i : Fin n) :
    ((stdOrderedBoundaryConfUpperHalfPlane n m).aerial i : ℂ) = (i.val : ℂ) + Complex.I := by
  rfl

/-- Boundary coordinate of the standard canonical configuration
`stdOrderedBoundaryConfUpperHalfPlane`. -/
@[simp, grind =]
theorem stdOrderedBoundaryConfUpperHalfPlane_boundary (n m : ℕ) (j : Fin m) :
    (stdOrderedBoundaryConfUpperHalfPlane n m).boundary j = (j.val : ℝ) := by rfl

noncomputable instance instInhabitedOrderedBoundaryConf (n m : ℕ) :
    Inhabited (OrderedBoundaryConfUpperHalfPlane n m) :=
  ⟨stdOrderedBoundaryConfUpperHalfPlane n m⟩

noncomputable instance instInhabitedConfUpperHalfPlane (n m : ℕ) :
    Inhabited (ConfUpperHalfPlane n m) :=
  ⟨(stdOrderedBoundaryConfUpperHalfPlane n m).toConfUpperHalfPlane⟩

/-- Diagonal scalar action of `UpperHalfPlaneAffineGroup` on `ConfUpperHalfPlane n m`. -/
noncomputable instance instSMulConfUpperHalfPlane (n m : ℕ) :
    SMul UpperHalfPlaneAffineGroup (ConfUpperHalfPlane n m) where
  smul g p :=
    { aerial := fun i ↦ g • p.aerial i
      boundary := fun j ↦ g • p.boundary j
      aerial_injective := fun i₁ i₂ h ↦ by
        have h' : g⁻¹ • (g • p.aerial i₁) = g⁻¹ • (g • p.aerial i₂) := congrArg (g⁻¹ • ·) h
        rw [inv_smul_smul, inv_smul_smul] at h'
        exact p.aerial_injective h'
      boundary_injective := fun j₁ j₂ h ↦ by
        have h' : g⁻¹ • (g • p.boundary j₁) = g⁻¹ • (g • p.boundary j₂) :=
          congrArg (g⁻¹ • ·) h
        rw [inv_smul_smul, inv_smul_smul] at h'
        exact p.boundary_injective h' }

@[simp, grind =]
theorem smul_confUpperHalfPlane_aerial {n m : ℕ} (g : UpperHalfPlaneAffineGroup)
    (p : ConfUpperHalfPlane n m) (i : Fin n) :
    (g • p).aerial i = g • p.aerial i := by rfl

@[simp, grind =]
theorem smul_confUpperHalfPlane_boundary {n m : ℕ} (g : UpperHalfPlaneAffineGroup)
    (p : ConfUpperHalfPlane n m) (j : Fin m) :
    (g • p).boundary j = g • p.boundary j := by rfl

/-- Diagonal `MulAction` of `UpperHalfPlaneAffineGroup` on `ConfUpperHalfPlane n m`. -/
noncomputable instance instMulActionConfUpperHalfPlane (n m : ℕ) :
    MulAction UpperHalfPlaneAffineGroup (ConfUpperHalfPlane n m) where
  one_smul p := by
    ext i <;> simp
  mul_smul g h p := by
    ext i <;> simp [mul_smul]

/-- Diagonal scalar action of `UpperHalfPlaneAffineGroup` on
`OrderedBoundaryConfUpperHalfPlane n m`. -/
noncomputable instance instSMulOrderedBoundaryConf (n m : ℕ) :
    SMul UpperHalfPlaneAffineGroup (OrderedBoundaryConfUpperHalfPlane n m) where
  smul g p :=
    { toConfUpperHalfPlane := g • p.toConfUpperHalfPlane
      boundary_strictMono := fun j₁ j₂ hij ↦ by
        change g.scale * p.boundary j₁ + g.shift < g.scale * p.boundary j₂ + g.shift
        have hmul := mul_lt_mul_of_pos_left (p.boundary_strictMono hij) g.scale_pos
        linarith }

@[simp, grind =]
theorem smul_orderedBoundaryConf_toConf {n m : ℕ} (g : UpperHalfPlaneAffineGroup)
    (p : OrderedBoundaryConfUpperHalfPlane n m) :
    (g • p).toConfUpperHalfPlane = g • p.toConfUpperHalfPlane := by rfl

/-- Orientation-preserving dilations `a > 0` preserve strict monotonicity of boundary points, giving
an action of `UpperHalfPlaneAffineGroup` on `OrderedBoundaryConfUpperHalfPlane n m`. -/
noncomputable instance instMulActionOrderedBoundaryConf (n m : ℕ) :
    MulAction UpperHalfPlaneAffineGroup (OrderedBoundaryConfUpperHalfPlane n m) where
  one_smul p := by
    ext i <;> simp [smul_orderedBoundaryConf_toConf]
  mul_smul g h p := by
    ext i <;> simp [smul_orderedBoundaryConf_toConf, mul_smul]

/-- **Sharp freeness characterization**: the scaling-translation group `UpperHalfPlaneAffineGroup`
acts freely on `ConfUpperHalfPlane n m` if and only if `2 ≤ 2 * n + m`. -/
theorem isFreeAction_confUpperHalfPlane_iff (n m : ℕ) :
    (∀ (g : UpperHalfPlaneAffineGroup) (p : ConfUpperHalfPlane n m), g • p = p → g = 1) ↔
      2 ≤ 2 * n + m := by
  constructor
  · intro hfree
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    let p₀ := (stdOrderedBoundaryConfUpperHalfPlane 0 m).toConfUpperHalfPlane
    let g₀ : UpperHalfPlaneAffineGroup := ⟨2, zero_lt_two, 0⟩
    have hfix : g₀ • p₀ = p₀ := by
      ext i
      · exact Fin.elim0 i
      · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · exact Fin.elim0 i
        · fin_cases i
          simp [g₀, p₀]
    have hg1 := hfree g₀ p₀ hfix
    have hs := congrArg UpperHalfPlaneAffineGroup.scale hg1
    norm_num [g₀] at hs
  · intro hdim g p hgp
    by_cases hn : 1 ≤ n
    · let i₀ : Fin n := ⟨0, hn⟩
      have hi : g • p.aerial i₀ = p.aerial i₀ := by
        simpa using congrArg (fun q ↦ q.aerial i₀) hgp
      have him := congrArg UpperHalfPlane.im hi
      rw [UpperHalfPlaneAffineGroup.im_smul_upperHalfPlane] at him
      have him_pos : (p.aerial i₀).im ≠ 0 := (p.aerial i₀).im_pos.ne'
      have hscale : g.scale = 1 := mul_right_cancel₀ him_pos (him.trans (one_mul _).symm)
      have hre := congrArg UpperHalfPlane.re hi
      rw [UpperHalfPlaneAffineGroup.re_smul_upperHalfPlane, hscale, one_mul] at hre
      have hshift : g.shift = 0 := by linarith
      ext
      · exact hscale
      · exact hshift
    · let j₀ : Fin m := ⟨0, by omega⟩
      let j₁ : Fin m := ⟨1, by omega⟩
      have hj₀ : g.scale * p.boundary j₀ + g.shift = p.boundary j₀ := by
        simpa using congrArg (fun q ↦ q.boundary j₀) hgp
      have hj₁ : g.scale * p.boundary j₁ + g.shift = p.boundary j₁ := by
        simpa using congrArg (fun q ↦ q.boundary j₁) hgp
      have hj10 : j₁ ≠ j₀ := by
        intro h
        injection h with h'
        omega
      have hne : p.boundary j₁ - p.boundary j₀ ≠ 0 :=
        sub_ne_zero.mpr (p.boundary_injective.ne hj10)
      have hdiff : g.scale * (p.boundary j₁ - p.boundary j₀) =
          1 * (p.boundary j₁ - p.boundary j₀) := by linarith
      have hscale : g.scale = 1 := mul_right_cancel₀ hne hdiff
      rw [hscale, one_mul] at hj₀
      have hshift : g.shift = 0 := by linarith
      ext
      · exact hscale
      · exact hshift

end UpperHalfPlaneConfiguration

section HyperbolicAngleRatio

/-- Kontsevich's hyperbolic difference ratio `(q - p) / (q - star p)` associated with an aerial
point `p : ℍ` and a second point `q : ℂ`, whose argument defines the Kontsevich angle map
`ϕ(p, q)`. -/
noncomputable def kontsevichAngleRatio (p : ℍ) (q : ℂ) : ℂ :=
  (q - (p : ℂ)) / (q - star (p : ℂ))

/-- Definitional unfolding of `PaperLib.Topology.kontsevichAngleRatio`. -/
theorem kontsevichAngleRatio_def (p : ℍ) (q : ℂ) :
    kontsevichAngleRatio p q = (q - (p : ℂ)) / (q - star (p : ℂ)) := by rfl

/-- For any `p : ℍ` and `q : ℂ` in the closed upper half-plane (`0 ≤ q.im`) with `q ≠ p`,
`kontsevichAngleRatio p q` is nonzero. -/
theorem kontsevichAngleRatio_ne_zero (p : ℍ) {q : ℂ} (hq_im : 0 ≤ q.im) (hne : q ≠ (p : ℂ)) :
    kontsevichAngleRatio p q ≠ 0 := by
  rw [kontsevichAngleRatio_def]
  refine div_ne_zero (sub_ne_zero.mpr hne) ?_
  intro hden
  have him := congrArg Complex.im hden
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
    Complex.zero_im, UpperHalfPlane.coe_im] at him
  exact (add_pos_of_nonneg_of_pos hq_im p.im_pos).ne' him

/-- Along the real boundary (`q.im = 0`), `kontsevichAngleRatio p q` has unit complex norm `1`, so
it maps `(ℍ, ℝ)` into the unit circle. -/
theorem norm_kontsevichAngleRatio_eq_one_of_im_eq_zero (p : ℍ) {q : ℂ} (hq : q.im = 0) :
    ‖kontsevichAngleRatio p q‖ = 1 := by
  rw [kontsevichAngleRatio_def, norm_div]
  have hconj : star (q - (p : ℂ)) = q - star (p : ℂ) := by
    rw [star_sub]
    congr 1
    apply Complex.ext
    · simp
    · simp [hq]
  have hnorm : ‖q - star (p : ℂ)‖ = ‖q - (p : ℂ)‖ := by
    rw [← hconj, norm_star]
  have hden_ne : ‖q - star (p : ℂ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, hq, zero_sub, neg_neg,
      Complex.zero_im, UpperHalfPlane.coe_im] at him
    exact p.coe_im_pos.ne' him
  rw [← hnorm]
  exact div_self hden_ne

/-- **Affine invariance of Kontsevich's angle ratio**: simultaneous transformation of `(p, q)` by
any `(a, b) ∈ UpperHalfPlaneAffineGroup` leaves `kontsevichAngleRatio` strictly invariant,
descending `dϕ(p, q)` to the reduced configuration space `C_{n, m}`. -/
theorem kontsevichAngleRatio_smul (g : UpperHalfPlaneAffineGroup) (p : ℍ) (q : ℂ) :
    kontsevichAngleRatio (g • p) ((g.scale : ℂ) * q + (g.shift : ℂ)) =
      kontsevichAngleRatio p q := by
  rw [kontsevichAngleRatio_def, kontsevichAngleRatio_def,
    UpperHalfPlaneAffineGroup.coe_smul_upperHalfPlane]
  have ha : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_pos.ne'
  have hnum :
      (g.scale : ℂ) * q + (g.shift : ℂ) - ((g.scale : ℂ) * (p : ℂ) + (g.shift : ℂ)) =
        (g.scale : ℂ) * (q - (p : ℂ)) := by ring
  have hden :
      (g.scale : ℂ) * q + (g.shift : ℂ) - star ((g.scale : ℂ) * (p : ℂ) + (g.shift : ℂ)) =
        (g.scale : ℂ) * (q - star (p : ℂ)) := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ ha]

end HyperbolicAngleRatio

end PaperLib.Topology
