module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Polarized Real Heisenberg Groups and Weyl Unitary Systems

This module constructs the polarized real Heisenberg topological group
`CStarAlgebra.PolarizedHeisenberg E` over an arbitrary real inner product space $E$ with group law
$$(x_1, y_1, z_1) \cdot (x_2, y_2, z_2) = (x_1 + x_2,\; y_1 + y_2,\; z_1 + z_2 +
\langle x_1, y_2 \rangle_{\mathbb{R}}),$$
proves that its group-theoretic center equals the central axis
$\{(0, 0, z) \mid z \in \mathbb{R}\}$,
defines strongly continuous Weyl unitary families `CStarAlgebra.WeylFamily E H lam` with phase
factor $\lambda \in \mathbb{R}$, and establishes the irreducibility-preserving bijection between
Weyl families with phase factor $\lambda$ and strongly continuous unitary representations of
`PolarizedHeisenberg E` acting on the center by $z \mapsto e^{i \lambda z} \cdot 1_H$, following
G. B. Folland (*Harmonic Analysis in Phase Space*, Annals of Mathematics Studies **122**, Princeton
University Press, 1989, Chapter 1) and J. Rosenberg (*A selective history of the Stone–von Neumann
theorem*, Contemp. Math. **365** (2004), 331–353).

## Main declarations

- Polarized real Heisenberg topological group (`CStarAlgebra.PolarizedHeisenberg`):
  `CStarAlgebra.PolarizedHeisenberg`, `CStarAlgebra.PolarizedHeisenberg.equivProd`,
  `CStarAlgebra.PolarizedHeisenberg.instGroup`,
  `CStarAlgebra.PolarizedHeisenberg.homeomorphProd`,
  `CStarAlgebra.PolarizedHeisenberg.instIsTopologicalGroup`,
  `CStarAlgebra.PolarizedHeisenberg.centralAxis`,
  `CStarAlgebra.PolarizedHeisenberg.center_eq_centralAxis`,
  `CStarAlgebra.PolarizedHeisenberg.inlMulInr_eq`,
  `CStarAlgebra.PolarizedHeisenberg.factor_central_inr_inl`.
- Weyl unitary families and Heisenberg unitary representations:
  `CStarAlgebra.WeylFamily`, `CStarAlgebra.WeylFamily.IsIrreducible`,
  `CStarAlgebra.WeylFamily.UnitarilyEquivalent`,
  `CStarAlgebra.HeisenbergUnitaryRep`, `CStarAlgebra.HeisenbergUnitaryRep.IsIrreducible`,
  `CStarAlgebra.WeylFamily.toHeisenbergRep`,
  `CStarAlgebra.HeisenbergUnitaryRep.toWeylFamily`,
  `CStarAlgebra.WeylFamily.toWeylFamily_toHeisenbergRep`,
  `CStarAlgebra.HeisenbergUnitaryRep.toHeisenbergRep_toWeylFamily`,
  `CStarAlgebra.WeylFamily.isIrreducible_toHeisenbergRep_iff`,
  `CStarAlgebra.WeylFamily.scalarWeylFamily`,
  `CStarAlgebra.WeylFamily.isIrreducible_scalarWeylFamily`.

All declarations in this module are proved under standard Lean axioms.
-/

public section
noncomputable section

universe u v w

open scoped InnerProductSpace

namespace CStarAlgebra

/-! ### Polarized Real Heisenberg Group over a Real Inner Product Space -/

/-- Polarized real Heisenberg group $H(E) = E \times E \times \mathbb{R}$ associated to a real
inner product space $E$. -/
structure PolarizedHeisenberg (E : Type u) where
  /-- First phase-space coordinate $x \in E$. -/
  x : E
  /-- Second phase-space coordinate $y \in E$. -/
  y : E
  /-- Central real coordinate $z \in \mathbb{R}$. -/
  z : ℝ

namespace PolarizedHeisenberg

section PureType

variable {E : Type u}

@[ext]
theorem ext {g h : PolarizedHeisenberg E} (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) :
    g = h := by
  cases g; cases h; cases hx; cases hy; cases hz; rfl

/-- Coordinate bijection $H(E) \simeq E \times E \times \mathbb{R}$. -/
def equivProd (E : Type u) : PolarizedHeisenberg E ≃ E × E × ℝ where
  toFun g := (g.x, g.y, g.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

@[simp]
lemma equivProd_apply (g : PolarizedHeisenberg E) : equivProd E g = (g.x, g.y, g.z) := by rfl

@[simp]
lemma equivProd_symm_apply (p : E × E × ℝ) :
    (equivProd E).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

end PureType

section ZeroStruct

variable {E : Type u} [Zero E]

/-- Identity element $(0, 0, 0)$ of `PolarizedHeisenberg E`. -/
instance instOne : One (PolarizedHeisenberg E) where
  one := ⟨0, 0, 0⟩

@[simp] lemma one_x : (1 : PolarizedHeisenberg E).x = 0 := by rfl

@[simp] lemma one_y : (1 : PolarizedHeisenberg E).y = 0 := by rfl

@[simp] lemma one_z : (1 : PolarizedHeisenberg E).z = 0 := by rfl

end ZeroStruct

section GroupAndTopology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarized Heisenberg multiplication
$(x_1, y_1, z_1)(x_2, y_2, z_2) = (x_1 + x_2, y_1 + y_2, z_1 + z_2 + \langle x_1, y_2 \rangle)$. -/
instance instMul : Mul (PolarizedHeisenberg E) where
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + ⟪g.x, h.y⟫_ℝ⟩

/-- Polarized Heisenberg inverse $(x, y, z)^{-1} = (-x, -y, -z + \langle x, y \rangle)$. -/
instance instInv : Inv (PolarizedHeisenberg E) where
  inv g := ⟨-g.x, -g.y, -g.z + ⟪g.x, g.y⟫_ℝ⟩

@[simp]
lemma mul_x (g h : PolarizedHeisenberg E) : (g * h).x = g.x + h.x := by rfl

@[simp]
lemma mul_y (g h : PolarizedHeisenberg E) : (g * h).y = g.y + h.y := by rfl

@[simp]
lemma mul_z (g h : PolarizedHeisenberg E) : (g * h).z = g.z + h.z + ⟪g.x, h.y⟫_ℝ := by rfl

@[simp]
lemma inv_x (g : PolarizedHeisenberg E) : g⁻¹.x = -g.x := by rfl

@[simp]
lemma inv_y (g : PolarizedHeisenberg E) : g⁻¹.y = -g.y := by rfl

@[simp]
lemma inv_z (g : PolarizedHeisenberg E) : g⁻¹.z = -g.z + ⟪g.x, g.y⟫_ℝ := by rfl

/-- Group structure on `PolarizedHeisenberg E`. -/
instance instGroup : Group (PolarizedHeisenberg E) where
  mul_assoc a b c := by
    ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    · simp only [mul_z, mul_x, mul_y, inner_add_left, inner_add_right]
      ring
  one_mul a := by
    ext <;> simp
  mul_one a := by
    ext <;> simp
  inv_mul_cancel a := by
    ext
    · exact neg_add_cancel a.x
    · exact neg_add_cancel a.y
    · simp only [mul_z, inv_z, inv_x, inner_neg_left, one_z]
      ring

end GroupAndTopology

section TopologyOnly

/-- Product topology on `PolarizedHeisenberg E` induced via `equivProd E`. -/
instance instTopologicalSpace {E : Type u} [TopologicalSpace E] :
    TopologicalSpace (PolarizedHeisenberg E) :=
  TopologicalSpace.induced (equivProd E) inferInstance

/-- Coordinate homeomorphism $H(E) \simeq_t E \times E \times \mathbb{R}$. -/
def homeomorphProd (E : Type u) [TopologicalSpace E] :
    PolarizedHeisenberg E ≃ₜ E × E × ℝ :=
  (equivProd E).toHomeomorphOfIsInducing ⟨rfl⟩

/-- `PolarizedHeisenberg E` is a Hausdorff space whenever `E` is Hausdorff. -/
instance instT2Space {E : Type u} [TopologicalSpace E] [T2Space E] :
    T2Space (PolarizedHeisenberg E) :=
  (homeomorphProd E).symm.t2Space

end TopologyOnly

section TopGroupAndCenter

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `PolarizedHeisenberg E` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (PolarizedHeisenberg E) where
  continuous_mul := by
    rw [(homeomorphProd E).isInducing.continuous_iff]
    have hx1 : Continuous fun p : PolarizedHeisenberg E × PolarizedHeisenberg E ↦ p.1.x :=
      continuous_fst.comp ((homeomorphProd E).continuous.comp continuous_fst)
    have hy1 : Continuous fun p : PolarizedHeisenberg E × PolarizedHeisenberg E ↦ p.1.y :=
      continuous_fst.comp (continuous_snd.comp
        ((homeomorphProd E).continuous.comp continuous_fst))
    have hz1 : Continuous fun p : PolarizedHeisenberg E × PolarizedHeisenberg E ↦ p.1.z :=
      continuous_snd.comp (continuous_snd.comp
        ((homeomorphProd E).continuous.comp continuous_fst))
    have hx2 : Continuous fun p : PolarizedHeisenberg E × PolarizedHeisenberg E ↦ p.2.x :=
      continuous_fst.comp ((homeomorphProd E).continuous.comp continuous_snd)
    have hy2 : Continuous fun p : PolarizedHeisenberg E × PolarizedHeisenberg E ↦ p.2.y :=
      continuous_fst.comp (continuous_snd.comp
        ((homeomorphProd E).continuous.comp continuous_snd))
    have hz2 : Continuous fun p : PolarizedHeisenberg E × PolarizedHeisenberg E ↦ p.2.z :=
      continuous_snd.comp (continuous_snd.comp
        ((homeomorphProd E).continuous.comp continuous_snd))
    exact (hx1.add hx2).prodMk ((hy1.add hy2).prodMk
      ((hz1.add hz2).add (hx1.inner hy2)))
  continuous_inv := by
    rw [(homeomorphProd E).isInducing.continuous_iff]
    have hx : Continuous fun g : PolarizedHeisenberg E ↦ g.x :=
      continuous_fst.comp (homeomorphProd E).continuous
    have hy : Continuous fun g : PolarizedHeisenberg E ↦ g.y :=
      continuous_fst.comp (continuous_snd.comp (homeomorphProd E).continuous)
    have hz : Continuous fun g : PolarizedHeisenberg E ↦ g.z :=
      continuous_snd.comp (continuous_snd.comp (homeomorphProd E).continuous)
    exact hx.neg.prodMk (hy.neg.prodMk (hz.neg.add (hx.inner hy)))

/-- Fundamental Heisenberg commutation relation
$(x, 0, 0)(0, y, 0) = (0, y, 0)(x, 0, 0)(0, 0, \langle x, y \rangle_{\mathbb{R}})$. -/
theorem inlMulInr_eq (x y : E) :
    (⟨x, 0, 0⟩ : PolarizedHeisenberg E) * ⟨0, y, 0⟩ =
      ⟨0, y, 0⟩ * ⟨x, 0, 0⟩ * ⟨0, 0, ⟪x, y⟫_ℝ⟩ := by
  ext <;> simp

/-- Canonical normal-ordered factorization $(x, y, z) = (0, 0, z)(0, y, 0)(x, 0, 0)$. -/
theorem factor_central_inr_inl (g : PolarizedHeisenberg E) :
    g = ⟨0, 0, g.z⟩ * ⟨0, g.y, 0⟩ * ⟨g.x, 0, 0⟩ := by
  ext <;> simp

variable (E) in
/-- Central axis subgroup $\{(0, 0, z) \mid z \in \mathbb{R}\}$ of `PolarizedHeisenberg E`. -/
def centralAxis : Subgroup (PolarizedHeisenberg E) where
  carrier := {g : PolarizedHeisenberg E | g.x = 0 ∧ g.y = 0}
  mul_mem' {g h} hg hh := ⟨by simp [hg.1, hh.1], by simp [hg.2, hh.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {g} hg := ⟨by simp [hg.1], by simp [hg.2]⟩

@[simp]
lemma mem_centralAxis_iff {g : PolarizedHeisenberg E} :
    g ∈ centralAxis E ↔ g.x = 0 ∧ g.y = 0 := by rfl

variable (E) in
/-- The group-theoretic center of `PolarizedHeisenberg E` equals `centralAxis E`. -/
theorem center_eq_centralAxis :
    Subgroup.center (PolarizedHeisenberg E) = centralAxis E := by
  ext g
  rw [Subgroup.mem_center_iff, mem_centralAxis_iff]
  constructor
  · intro hc
    have hx0 : g.x = 0 := by
      have hz := congrArg PolarizedHeisenberg.z (hc ⟨0, g.x, 0⟩)
      simp only [mul_z, inner_zero_left, add_zero, zero_add] at hz
      have hinner : ⟪g.x, g.x⟫_ℝ = 0 := by linarith
      exact inner_self_eq_zero.mp hinner
    have hy0 : g.y = 0 := by
      have hz := congrArg PolarizedHeisenberg.z (hc ⟨g.y, 0, 0⟩)
      simp only [mul_z, inner_zero_right, add_zero, zero_add] at hz
      have hinner : ⟪g.y, g.y⟫_ℝ = 0 := by linarith
      exact inner_self_eq_zero.mp hinner
    exact ⟨hx0, hy0⟩
  · rintro ⟨hx, hy⟩ h
    ext
    · simp [hx]
    · simp [hy]
    · simp [hx, hy, add_comm]

end TopGroupAndCenter

end PolarizedHeisenberg

/-! ### Strongly Continuous Weyl Families and Heisenberg Unitary Representations -/

/-- A strongly continuous Weyl family $(U, V)$ of unitary operators indexed by a real inner product
space $E$ on a complex Hilbert space $H$ with phase factor $\lambda \in \mathbb{R}$, satisfying
$U_x V_y = e^{i \lambda \langle x, y \rangle_{\mathbb{R}}} V_y U_x$. -/
structure WeylFamily (E : Type u) (H : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (lam : ℝ) where
  /-- First strongly continuous unitary group $x \mapsto U_x$. -/
  unitaryU : E → unitary (H →L[ℂ] H)
  /-- Second strongly continuous unitary group $y \mapsto V_y$. -/
  unitaryV : E → unitary (H →L[ℂ] H)
  /-- Identity $U_0 = 1$. -/
  unitaryU_zero : unitaryU 0 = 1
  /-- Group law $U_{x_1 + x_2} = U_{x_1} U_{x_2}$. -/
  unitaryU_add : ∀ x₁ x₂ : E, unitaryU (x₁ + x₂) = unitaryU x₁ * unitaryU x₂
  /-- Identity $V_0 = 1$. -/
  unitaryV_zero : unitaryV 0 = 1
  /-- Group law $V_{y_1 + y_2} = V_{y_1} V_{y_2}$. -/
  unitaryV_add : ∀ y₁ y₂ : E, unitaryV (y₁ + y₂) = unitaryV y₁ * unitaryV y₂
  /-- Strong operator continuity of $x \mapsto U_x \xi$. -/
  continuous_unitaryU : ∀ ξ : H, Continuous fun x : E ↦ (unitaryU x : H →L[ℂ] H) ξ
  /-- Strong operator continuity of $y \mapsto V_y \xi$. -/
  continuous_unitaryV : ∀ ξ : H, Continuous fun y : E ↦ (unitaryV y : H →L[ℂ] H) ξ
  /-- Exponentiated Weyl commutation relation
  $U_x V_y = e^{i \lambda \langle x, y \rangle_{\mathbb{R}}} V_y U_x$. -/
  weyl_comm : ∀ x y : E,
    (unitaryU x : H →L[ℂ] H) * (unitaryV y : H →L[ℂ] H) =
      Complex.exp (((lam * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        ((unitaryV y : H →L[ℂ] H) * (unitaryU x : H →L[ℂ] H))

/-- A strongly continuous unitary representation $\pi : H(E) \to \mathcal{U}(H)$ of the polarized
real Heisenberg group. -/
structure HeisenbergUnitaryRep (E : Type u) (H : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Underlying group homomorphism $H(E) \to \mathcal{U}(H)$. -/
  toMonoidHom : PolarizedHeisenberg E →* unitary (H →L[ℂ] H)
  /-- Strong operator continuity of every orbit $g \mapsto \pi(g)\xi$. -/
  continuous_orbit : ∀ ξ : H,
    Continuous fun g : PolarizedHeisenberg E ↦ (toMonoidHom g : H →L[ℂ] H) ξ

namespace HeisenbergUnitaryRep

variable {E : Type u} {H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[ext]
theorem ext {π₁ π₂ : HeisenbergUnitaryRep E H}
    (h : ∀ g : PolarizedHeisenberg E, π₁.toMonoidHom g = π₂.toMonoidHom g) : π₁ = π₂ := by
  cases π₁; cases π₂
  congr
  exact MonoidHom.ext h

/-- Operator-valued evaluation $\pi(g) \in \mathcal{B}(H)$. -/
def op (π : HeisenbergUnitaryRep E H) (g : PolarizedHeisenberg E) : H →L[ℂ] H :=
  (π.toMonoidHom g : H →L[ℂ] H)

@[simp]
lemma op_one (π : HeisenbergUnitaryRep E H) : π.op 1 = 1 := by
  simp [op]

@[simp]
lemma op_mul (π : HeisenbergUnitaryRep E H) (g h : PolarizedHeisenberg E) :
    π.op (g * h) = π.op g * π.op h := by
  simp [op]

/-- Schur/commutant irreducibility of a Heisenberg unitary representation: $H$ is non-trivial and
every bounded operator commuting with all $\pi(g)$ is a scalar multiple of $1_H$. -/
def IsIrreducible (π : HeisenbergUnitaryRep E H) : Prop :=
  Nontrivial H ∧
    ∀ T : H →L[ℂ] H, (∀ g : PolarizedHeisenberg E, T * π.op g = π.op g * T) →
      ∃ c : ℂ, T = c • 1

theorem isIrreducible_iff (π : HeisenbergUnitaryRep E H) :
    π.IsIrreducible ↔
      Nontrivial H ∧
        ∀ T : H →L[ℂ] H, (∀ g : PolarizedHeisenberg E, T * π.op g = π.op g * T) →
          ∃ c : ℂ, T = c • 1 := by rfl

end HeisenbergUnitaryRep

namespace WeylFamily

section Correspondence

section SingleH

variable {E : Type u} {H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[ext]
theorem ext {lam : ℝ} {W₁ W₂ : WeylFamily E H lam}
    (hU : ∀ x : E, W₁.unitaryU x = W₂.unitaryU x)
    (hV : ∀ y : E, W₁.unitaryV y = W₂.unitaryV y) : W₁ = W₂ := by
  cases W₁; cases W₂
  have hU' : _ = _ := funext hU
  have hV' : _ = _ := funext hV
  cases hU'; cases hV'; rfl

/-- Schur/commutant irreducibility of a Weyl family: $H$ is non-trivial and the joint commutant
$\{U_x, V_y \mid x, y \in E\}'$ consists solely of scalar multiples of $1_H$. -/
def IsIrreducible {lam : ℝ} (W : WeylFamily E H lam) : Prop :=
  Nontrivial H ∧
    ∀ T : H →L[ℂ] H,
      (∀ x : E, T * (W.unitaryU x : H →L[ℂ] H) = (W.unitaryU x : H →L[ℂ] H) * T) →
      (∀ y : E, T * (W.unitaryV y : H →L[ℂ] H) = (W.unitaryV y : H →L[ℂ] H) * T) →
      ∃ c : ℂ, T = c • 1

theorem isIrreducible_iff {lam : ℝ} (W : WeylFamily E H lam) :
    W.IsIrreducible ↔
      Nontrivial H ∧
        ∀ T : H →L[ℂ] H,
          (∀ x : E, T * (W.unitaryU x : H →L[ℂ] H) = (W.unitaryU x : H →L[ℂ] H) * T) →
          (∀ y : E, T * (W.unitaryV y : H →L[ℂ] H) = (W.unitaryV y : H →L[ℂ] H) * T) →
          ∃ c : ℂ, T = c • 1 := by rfl

end SingleH

section TwoH

variable {E : Type u} {H₁ : Type v} {H₂ : Type w}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unitary equivalence between two Weyl families with the same phase factor $\lambda$. -/
def UnitarilyEquivalent {lam : ℝ} (W₁ : WeylFamily E H₁ lam) (W₂ : WeylFamily E H₂ lam) :
    Prop :=
  ∃ T : H₁ ≃ₗᵢ[ℂ] H₂,
    (∀ (x : E) (ξ : H₁), T ((W₁.unitaryU x : H₁ →L[ℂ] H₁) ξ) =
      (W₂.unitaryU x : H₂ →L[ℂ] H₂) (T ξ)) ∧
    (∀ (y : E) (ξ : H₁), T ((W₁.unitaryV y : H₁ →L[ℂ] H₁) ξ) =
      (W₂.unitaryV y : H₂ →L[ℂ] H₂) (T ξ))

/-- Symmetry of unitary equivalence of Weyl families. -/
theorem UnitarilyEquivalent.symm {lam : ℝ} {W₁ : WeylFamily E H₁ lam}
    {W₂ : WeylFamily E H₂ lam} (h : UnitarilyEquivalent W₁ W₂) :
    UnitarilyEquivalent W₂ W₁ := by
  rcases h with ⟨T, hU, hV⟩
  refine ⟨T.symm, fun x η ↦ ?_, fun y η ↦ ?_⟩
  · apply T.injective
    simp [hU x (T.symm η)]
  · apply T.injective
    simp [hV y (T.symm η)]

/-- Transitivity of unitary equivalence of Weyl families. -/
theorem UnitarilyEquivalent.trans {H₃ : Type*}
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {lam : ℝ} {W₁ : WeylFamily E H₁ lam} {W₂ : WeylFamily E H₂ lam} {W₃ : WeylFamily E H₃ lam}
    (h₁₂ : UnitarilyEquivalent W₁ W₂) (h₂₃ : UnitarilyEquivalent W₂ W₃) :
    UnitarilyEquivalent W₁ W₃ := by
  rcases h₁₂ with ⟨T₁, hU₁, hV₁⟩
  rcases h₂₃ with ⟨T₂, hU₂, hV₂⟩
  refine ⟨T₁.trans T₂, fun x ξ ↦ ?_, fun y ξ ↦ ?_⟩
  · change T₂ (T₁ ((W₁.unitaryU x : H₁ →L[ℂ] H₁) ξ)) =
      (W₃.unitaryU x : H₃ →L[ℂ] H₃) (T₂ (T₁ ξ))
    rw [hU₁, hU₂]
  · change T₂ (T₁ ((W₁.unitaryV y : H₁ →L[ℂ] H₁) ξ)) =
      (W₃.unitaryV y : H₃ →L[ℂ] H₃) (T₂ (T₁ ξ))
    rw [hV₁, hV₂]

end TwoH

section ReflAndHelpers

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reflexivity of unitary equivalence of Weyl families. -/
theorem UnitarilyEquivalent.refl {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (W : WeylFamily E H lam) :
    UnitarilyEquivalent W W :=
  ⟨LinearIsometryEquiv.refl ℂ H, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (H) in
private def phaseUnitary (θ : ℝ) : unitary (H →L[ℂ] H) :=
  ⟨Complex.exp ((θ : ℂ) * Complex.I) • 1, by
    rw [Unitary.mem_iff]
    have hnorm : star (Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_one, Algebra.smul_mul_assoc, one_mul, smul_smul, hnorm, one_smul]
    · rw [star_smul, star_one, Algebra.mul_smul_comm, mul_one, smul_smul, hnorm, one_smul]⟩

private lemma coe_phaseUnitary (θ : ℝ) :
    (phaseUnitary H θ : H →L[ℂ] H) = Complex.exp ((θ : ℂ) * Complex.I) • 1 := rfl

private lemma norm_coe_unitary_le_one (u : unitary (H →L[ℂ] H)) : ‖(u : H →L[ℂ] H)‖ ≤ 1 := by
  have h1 : ‖(u : H →L[ℂ] H)‖ * ‖(u : H →L[ℂ] H)‖ = ‖(1 : H →L[ℂ] H)‖ := by
    rw [← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self]
  have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  nlinarith [norm_nonneg (u : H →L[ℂ] H)]

omit [CompleteSpace H] in
private lemma strongContinuous_mul_of_norm_one {X : Type*} [TopologicalSpace X]
    {A B : X → (H →L[ℂ] H)} (hA_norm : ∀ x : X, ‖A x‖ ≤ 1)
    (hA : ∀ ξ : H, Continuous fun x : X ↦ A x ξ)
    (hB : ∀ ξ : H, Continuous fun x : X ↦ B x ξ) (ξ : H) :
    Continuous fun x : X ↦ A x (B x ξ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp ((hA (B x₀ ξ)).tendsto x₀) (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp ((hB ξ).tendsto x₀) (ε / 2) (half_pos hε)
  refine (h1.and h2).mono fun x ⟨hx1, hx2⟩ ↦ ?_
  rw [dist_eq_norm] at hx1 hx2 ⊢
  have hsplit : A x (B x ξ) - A x₀ (B x₀ ξ) =
      A x (B x ξ - B x₀ ξ) + (A x (B x₀ ξ) - A x₀ (B x₀ ξ)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  have hle1 : ‖A x (B x ξ - B x₀ ξ)‖ ≤ ‖B x ξ - B x₀ ξ‖ := by
    calc
      ‖A x (B x ξ - B x₀ ξ)‖ ≤ ‖A x‖ * ‖B x ξ - B x₀ ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖B x ξ - B x₀ ξ‖ := mul_le_mul_of_nonneg_right (hA_norm x) (norm_nonneg _)
      _ = ‖B x ξ - B x₀ ξ‖ := one_mul _
  calc
    ‖A x (B x ξ - B x₀ ξ) + (A x (B x₀ ξ) - A x₀ (B x₀ ξ))‖
      ≤ ‖A x (B x ξ - B x₀ ξ)‖ + ‖A x (B x₀ ξ) - A x₀ (B x₀ ξ)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hle1 hx2) hx1
    _ = ε := add_halves ε

end ReflAndHelpers

variable {E : Type u} {H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strongly continuous Heisenberg unitary representation
$\pi_W(x, y, z) = e^{i \lambda z} V_y U_x$ associated to a Weyl family $W$. -/
def toHeisenbergRep {lam : ℝ} (W : WeylFamily E H lam) : HeisenbergUnitaryRep E H where
  toMonoidHom :=
    { toFun := fun g ↦ phaseUnitary H (lam * g.z) * W.unitaryV g.y * W.unitaryU g.x
      map_one' := by
        apply Subtype.ext
        simp [coe_phaseUnitary, W.unitaryU_zero, W.unitaryV_zero]
      map_mul' := fun g h ↦ by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, coe_phaseUnitary, PolarizedHeisenberg.mul_x,
          PolarizedHeisenberg.mul_y, PolarizedHeisenberg.mul_z, W.unitaryU_add, W.unitaryV_add]
        have hcomm := W.weyl_comm g.x h.y
        have hexp : Complex.exp (((lam * (g.z + h.z + ⟪g.x, h.y⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((lam * h.z : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((lam * ⟪g.x, h.y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          push_cast
          ring_nf
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
        calc
          Complex.exp (((lam * (g.z + h.z + ⟪g.x, h.y⟫_ℝ) : ℝ) : ℂ) * Complex.I) •
              ((W.unitaryV g.y : H →L[ℂ] H) * (W.unitaryV h.y : H →L[ℂ] H) *
                ((W.unitaryU g.x : H →L[ℂ] H) * (W.unitaryU h.x : H →L[ℂ] H)))
            = (Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((lam * h.z : ℝ) : ℂ) * Complex.I)) •
              ((W.unitaryV g.y : H →L[ℂ] H) *
                (Complex.exp (((lam * ⟪g.x, h.y⟫_ℝ : ℝ) : ℂ) * Complex.I) •
                  ((W.unitaryV h.y : H →L[ℂ] H) * (W.unitaryU g.x : H →L[ℂ] H))) *
                (W.unitaryU h.x : H →L[ℂ] H)) := by
              rw [hexp, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
              simp only [mul_assoc]
          _ = (Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((lam * h.z : ℝ) : ℂ) * Complex.I)) •
              ((W.unitaryV g.y : H →L[ℂ] H) *
                ((W.unitaryU g.x : H →L[ℂ] H) * (W.unitaryV h.y : H →L[ℂ] H)) *
                (W.unitaryU h.x : H →L[ℂ] H)) := by rw [← hcomm]
          _ = (Complex.exp (((lam * h.z : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I)) •
              ((W.unitaryV g.y : H →L[ℂ] H) * (W.unitaryU g.x : H →L[ℂ] H) *
                ((W.unitaryV h.y : H →L[ℂ] H) * (W.unitaryU h.x : H →L[ℂ] H))) := by
              rw [mul_comm (Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I))]
              simp only [mul_assoc] }
  continuous_orbit := fun ξ ↦ by
    have hx : Continuous fun g : PolarizedHeisenberg E ↦ g.x :=
      continuous_fst.comp (PolarizedHeisenberg.homeomorphProd E).continuous
    have hy : Continuous fun g : PolarizedHeisenberg E ↦ g.y :=
      continuous_fst.comp (continuous_snd.comp
        (PolarizedHeisenberg.homeomorphProd E).continuous)
    have hz : Continuous fun g : PolarizedHeisenberg E ↦ g.z :=
      continuous_snd.comp (continuous_snd.comp
        (PolarizedHeisenberg.homeomorphProd E).continuous)
    have hVU : ∀ η : H, Continuous fun g : PolarizedHeisenberg E ↦
        (W.unitaryV g.y : H →L[ℂ] H) ((W.unitaryU g.x : H →L[ℂ] H) η) := fun η ↦
      strongContinuous_mul_of_norm_one
        (A := fun g : PolarizedHeisenberg E ↦ (W.unitaryV g.y : H →L[ℂ] H))
        (B := fun g : PolarizedHeisenberg E ↦ (W.unitaryU g.x : H →L[ℂ] H))
        (fun g ↦ norm_coe_unitary_le_one (W.unitaryV g.y))
        (fun ζ ↦ (W.continuous_unitaryV ζ).comp hy)
        (fun ζ ↦ (W.continuous_unitaryU ζ).comp hx) η
    have hexp : Continuous fun g : PolarizedHeisenberg E ↦
        Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul hz)).mul continuous_const)
    change Continuous fun g : PolarizedHeisenberg E ↦
      Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I) •
        (W.unitaryV g.y : H →L[ℂ] H) ((W.unitaryU g.x : H →L[ℂ] H) ξ)
    exact hexp.smul (hVU ξ)

@[simp]
lemma toHeisenbergRep_op {lam : ℝ} (W : WeylFamily E H lam) (g : PolarizedHeisenberg E) :
    W.toHeisenbergRep.op g =
      Complex.exp (((lam * g.z : ℝ) : ℂ) * Complex.I) •
        ((W.unitaryV g.y : H →L[ℂ] H) * (W.unitaryU g.x : H →L[ℂ] H)) := by
  simp [HeisenbergUnitaryRep.op, toHeisenbergRep, coe_phaseUnitary, Algebra.smul_mul_assoc,
    mul_assoc]

end Correspondence

end WeylFamily

namespace HeisenbergUnitaryRep

variable {E : Type u} {H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Weyl family $(U_x = \pi(x, 0, 0),\; V_y = \pi(0, y, 0))$ extracted from a strongly continuous
Heisenberg unitary representation $\pi$ acting on the center by $z \mapsto e^{i \lambda z} 1_H$. -/
def toWeylFamily (π : HeisenbergUnitaryRep E H) (lam : ℝ)
    (hcentral : ∀ z : ℝ, π.op ⟨0, 0, z⟩ = Complex.exp (((lam * z : ℝ) : ℂ) * Complex.I) • 1) :
    WeylFamily E H lam where
  unitaryU x := π.toMonoidHom ⟨x, 0, 0⟩
  unitaryV y := π.toMonoidHom ⟨0, y, 0⟩
  unitaryU_zero := π.toMonoidHom.map_one
  unitaryU_add x₁ x₂ := by
    have hm : (⟨x₁ + x₂, 0, 0⟩ : PolarizedHeisenberg E) = ⟨x₁, 0, 0⟩ * ⟨x₂, 0, 0⟩ := by
      ext <;> simp
    rw [hm, π.toMonoidHom.map_mul]
  unitaryV_zero := π.toMonoidHom.map_one
  unitaryV_add y₁ y₂ := by
    have hm : (⟨0, y₁ + y₂, 0⟩ : PolarizedHeisenberg E) = ⟨0, y₁, 0⟩ * ⟨0, y₂, 0⟩ := by
      ext <;> simp
    rw [hm, π.toMonoidHom.map_mul]
  continuous_unitaryU ξ := by
    have hc : Continuous (fun x : E ↦ (⟨x, 0, 0⟩ : PolarizedHeisenberg E)) := by
      rw [(PolarizedHeisenberg.homeomorphProd E).isInducing.continuous_iff]
      exact continuous_id.prodMk (continuous_const.prodMk continuous_const)
    exact (π.continuous_orbit ξ).comp hc
  continuous_unitaryV ξ := by
    have hc : Continuous (fun y : E ↦ (⟨0, y, 0⟩ : PolarizedHeisenberg E)) := by
      rw [(PolarizedHeisenberg.homeomorphProd E).isInducing.continuous_iff]
      exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact (π.continuous_orbit ξ).comp hc
  weyl_comm x y := by
    change π.op ⟨x, 0, 0⟩ * π.op ⟨0, y, 0⟩ =
      Complex.exp (((lam * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • (π.op ⟨0, y, 0⟩ * π.op ⟨x, 0, 0⟩)
    rw [← π.op_mul, PolarizedHeisenberg.inlMulInr_eq, π.op_mul, π.op_mul, hcentral]
    simp [Algebra.mul_smul_comm]

@[simp]
lemma toWeylFamily_unitaryU (π : HeisenbergUnitaryRep E H) (lam : ℝ)
    (hcentral : ∀ z : ℝ, π.op ⟨0, 0, z⟩ = Complex.exp (((lam * z : ℝ) : ℂ) * Complex.I) • 1)
    (x : E) : (π.toWeylFamily lam hcentral).unitaryU x = π.toMonoidHom ⟨x, 0, 0⟩ := by rfl

@[simp]
lemma toWeylFamily_unitaryV (π : HeisenbergUnitaryRep E H) (lam : ℝ)
    (hcentral : ∀ z : ℝ, π.op ⟨0, 0, z⟩ = Complex.exp (((lam * z : ℝ) : ℂ) * Complex.I) • 1)
    (y : E) : (π.toWeylFamily lam hcentral).unitaryV y = π.toMonoidHom ⟨0, y, 0⟩ := by rfl

/-- Right-inverse identity `(π.toWeylFamily lam hcentral).toHeisenbergRep = π`. -/
theorem toHeisenbergRep_toWeylFamily (π : HeisenbergUnitaryRep E H) (lam : ℝ)
    (hcentral : ∀ z : ℝ, π.op ⟨0, 0, z⟩ = Complex.exp (((lam * z : ℝ) : ℂ) * Complex.I) • 1) :
    (π.toWeylFamily lam hcentral).toHeisenbergRep = π := by
  apply HeisenbergUnitaryRep.ext
  intro g
  apply Subtype.ext
  change (π.toWeylFamily lam hcentral).toHeisenbergRep.op g = π.op g
  rw [WeylFamily.toHeisenbergRep_op]
  conv_rhs => rw [PolarizedHeisenberg.factor_central_inr_inl g, π.op_mul, π.op_mul, hcentral g.z]
  simp [op, Algebra.smul_mul_assoc, mul_assoc]

end HeisenbergUnitaryRep

namespace WeylFamily

section Correspondence2

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section GeneralH

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Left-inverse identity: restricting `W.toHeisenbergRep` recovers `W`. -/
theorem toWeylFamily_toHeisenbergRep {lam : ℝ} (W : WeylFamily E H lam) :
    W.toHeisenbergRep.toWeylFamily lam
      (fun z ↦ by simp [W.unitaryU_zero, W.unitaryV_zero]) = W := by
  apply WeylFamily.ext <;> intro x <;> apply Subtype.ext
  · simp [toHeisenbergRep, coe_phaseUnitary, W.unitaryV_zero]
  · simp [toHeisenbergRep, coe_phaseUnitary, W.unitaryU_zero]

/-- Irreducibility preservation: `W.toHeisenbergRep` is irreducible iff `W` is irreducible. -/
theorem isIrreducible_toHeisenbergRep_iff {lam : ℝ} (W : WeylFamily E H lam) :
    W.toHeisenbergRep.IsIrreducible ↔ W.IsIrreducible := by
  constructor
  · rintro ⟨hH, hcomm⟩
    refine ⟨hH, fun T hTU hTV ↦ hcomm T fun g ↦ ?_⟩
    rw [W.toHeisenbergRep_op, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← mul_assoc, hTV g.y, mul_assoc, hTU g.x, ← mul_assoc]
  · rintro ⟨hH, hcomm⟩
    refine ⟨hH, fun T hT ↦ hcomm T (fun x ↦ ?_) (fun y ↦ ?_)⟩
    · have hx := hT ⟨x, 0, 0⟩
      simpa [W.unitaryV_zero] using hx
    · have hy := hT ⟨0, y, 0⟩
      simpa [W.unitaryU_zero] using hy

end GeneralH

/-- One-dimensional character Weyl family $(e^{i \langle \mu_1, x \rangle},\;
e^{i \langle \mu_2, y \rangle})$ on $\mathbb{C}$ with phase factor $\lambda = 0$. -/
def scalarWeylFamily (μ₁ μ₂ : E) : WeylFamily E ℂ 0 where
  unitaryU x := phaseUnitary ℂ ⟪μ₁, x⟫_ℝ
  unitaryV y := phaseUnitary ℂ ⟪μ₂, y⟫_ℝ
  unitaryU_zero := by
    apply Subtype.ext; simp [coe_phaseUnitary]
  unitaryU_add x₁ x₂ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, coe_phaseUnitary, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, smul_smul]
    rw [← Complex.exp_add, inner_add_right, Complex.ofReal_add, add_mul, add_comm]
  unitaryV_zero := by
    apply Subtype.ext; simp [coe_phaseUnitary]
  unitaryV_add y₁ y₂ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, coe_phaseUnitary, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, smul_smul]
    rw [← Complex.exp_add, inner_add_right, Complex.ofReal_add, add_mul, add_comm]
  continuous_unitaryU z := by
    change Continuous fun x : E ↦ Complex.exp ((⟪μ₁, x⟫_ℝ : ℂ) * Complex.I) * z
    refine Continuous.mul ?_ continuous_const
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
  continuous_unitaryV z := by
    change Continuous fun y : E ↦ Complex.exp ((⟪μ₂, y⟫_ℝ : ℂ) * Complex.I) * z
    refine Continuous.mul ?_ continuous_const
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
  weyl_comm x y := by
    simp [coe_phaseUnitary, Algebra.mul_smul_comm, smul_smul, mul_comm]

/-- Every one-dimensional character Weyl family on $\mathbb{C}$ is irreducible. -/
theorem isIrreducible_scalarWeylFamily (μ₁ μ₂ : E) :
    (scalarWeylFamily μ₁ μ₂).IsIrreducible := by
  refine ⟨inferInstance, fun T _ _ ↦ ⟨T 1, ?_⟩⟩
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z • (1 : ℂ) := (mul_one z).symm
  conv_lhs => rw [hz, map_smul]
  simp [mul_comm]

end Correspondence2

end WeylFamily

end CStarAlgebra
