module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Framed Quiver Representations and Nakajima Quiver Variety Dimension Identities

This module develops doubled framed quiver representations on `TauCeti.QuiverRep` together with the
representation, framing, gauge, cotangent doubled, weight-defect, and expected complex and real
dimension invariants of Nakajima quiver varieties directly on `(Q : Type u) [Quiver.{v} Q]`,
proves Hamiltonian symplectic-reduction, Cartan self-pairing, framing biadditivity, quadratic
gauge-shift, and `Qᵒᵖ` orientation-invariance identities, establishes `Module.finrank` vector-space
dimension bridges over fields, and evaluates the Kronecker quiver invariants on
`TauCeti.Quiver.Kronecker Bool`.

## Main declarations

- `Quiver.FramedQuiverRep`, `Quiver.FramedQuiverRep.zero`, `Quiver.FramedQuiverRep.gaugeDimVec`,
  `Quiver.FramedQuiverRep.framingDimVec`: doubled framed quiver representations built on
  `TauCeti.QuiverRep` and their integer gauge and framing dimension vectors.
- `Quiver.repSpaceDim`, `Quiver.framingPairing`, `Quiver.framingBilinMap`, `Quiver.gaugeDim`,
  `Quiver.doubledRepDim`, `Quiver.nakajimaDefect`, `Quiver.nakajimaExpectedDim`,
  `Quiver.nakajimaRealDim`: Nakajima quiver variety dimension invariants.
- `Quiver.titsForm_eq_gaugeDim_sub_repSpaceDim`,
  `Quiver.titsPolarForm_self_eq_two_mul_gaugeDim_sub_repSpaceDim`,
  `Quiver.nakajimaExpectedDim_eq_doubledRepDim_sub_two_gaugeDim`,
  `Quiver.nakajimaExpectedDim_eq_two_framingPairing_sub_titsPolarForm`,
  `Quiver.nakajimaRealDim_eq_two_doubledRepDim_sub_four_gaugeDim`: symplectic-reduction and Cartan
  self-pairing dimension identities.
- `Quiver.framingPairing_add_right`, `Quiver.framingPairing_add_left`,
  `Quiver.nakajimaDefect_add_right`, `Quiver.nakajimaDefect_add_left`,
  `Quiver.nakajimaExpectedDim_add_left`: framing biadditivity and quadratic gauge-shift expansions.
- `Quiver.repSpaceDim_opposite`, `Quiver.titsForm_opposite`, `Quiver.doubledRepDim_opposite`,
  `Quiver.nakajimaDefect_opposite`, `Quiver.nakajimaExpectedDim_opposite`: orientation invariance
  under arrow reversal `Qᵒᵖ`.
- `Quiver.repSpaceDim_dimVector_eq_finrank`, `Quiver.framingPairing_dimVec_eq_finrank`,
  `Quiver.gaugeDim_dimVector_eq_finrank`: vector-space `Module.finrank` bridges over fields.
-/

@[expose] public section

section FramedQuiverRepresentations

open scoped BigOperators ZeroObject
open CategoryTheory CategoryTheory.Limits Opposite

namespace Quiver

universe w u v t m

/-- A *doubled framed quiver representation* of a quiver `Q` over a ring `k` with vertex framing
modules `W : Q → Type m`, consisting of an unframed quiver representation
`rep : TauCeti.QuiverRep.{w, u, v, t} k Q`, incoming framing linear maps
`inMap i : W i →ₗ[k] vertexSpace i`, and outgoing co-framing linear maps
`outMap i : vertexSpace i →ₗ[k] W i` modeling Nakajima's cotangent space $\mathbf{M}(V, W)$. -/
@[ext]
structure FramedQuiverRep (k : Type w) (Q : Type u) [Ring k] [Quiver.{v} Q]
    (W : Q → Type m) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] where
  /-- Underlying unframed quiver representation $V \in \mathrm{Rep}_k(Q)$. -/
  rep : TauCeti.QuiverRep.{w, u, v, t} k Q
  /-- Incoming framing homomorphisms $I_i : W_i \to_k V_i$ at each vertex $i \in Q$. -/
  inMap : ∀ i : Q, W i →ₗ[k] TauCeti.QuiverRep.vertexSpace k Q rep i
  /-- Outgoing co-framing homomorphisms $J_i : V_i \to_k W_i$ at each vertex $i \in Q$. -/
  outMap : ∀ i : Q, TauCeti.QuiverRep.vertexSpace k Q rep i →ₗ[k] W i

namespace FramedQuiverRep

section Ring

variable {k : Type w} {Q : Type u} [Ring k] [Quiver.{v} Q]
  {W : Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

variable (k Q W) in
/-- The zero doubled framed quiver representation, with underlying zero functor `0` and zero
incoming and outgoing framing maps. -/
noncomputable def zero : FramedQuiverRep.{w, u, v, w, m} k Q W where
  rep := 0
  inMap _ := 0
  outMap _ := 0

/-- Default `Inhabited` instance on `FramedQuiverRep` given by `FramedQuiverRep.zero`. -/
noncomputable instance instInhabited : Inhabited (FramedQuiverRep.{w, u, v, w, m} k Q W) :=
  ⟨zero k Q W⟩

/-- The underlying representation of `FramedQuiverRep.zero` is `0`. -/
@[simp, grind =]
theorem zero_rep : (zero k Q W).rep = 0 :=
  rfl

/-- Every incoming framing map of `FramedQuiverRep.zero` is `0`. -/
@[simp, grind =]
theorem zero_inMap (i : Q) : (zero k Q W).inMap i = 0 :=
  rfl

/-- Every outgoing co-framing map of `FramedQuiverRep.zero` is `0`. -/
@[simp, grind =]
theorem zero_outMap (i : Q) : (zero k Q W).outMap i = 0 :=
  rfl

/-- Gauge dimension vector $i \mapsto (\mathrm{rk}_k(V_i) : \mathbb{Z}) \in \mathbb{Z}^Q$ of a
framed quiver representation, using `Module.finrank` (which evaluates to `0` if $V_i$ is not free
of finite rank over $k$). -/
noncomputable def gaugeDimVec (F : FramedQuiverRep.{w, u, v, t, m} k Q W) : Q → ℤ :=
  fun i ↦ (Module.finrank k (TauCeti.QuiverRep.vertexSpace k Q F.rep i) : ℤ)

/-- Unfolded definition of `Quiver.FramedQuiverRep.gaugeDimVec`. -/
theorem gaugeDimVec_def (F : FramedQuiverRep.{w, u, v, t, m} k Q W) :
    F.gaugeDimVec = fun i ↦ (Module.finrank k (TauCeti.QuiverRep.vertexSpace k Q F.rep i) : ℤ) :=
  rfl

/-- Evaluation of `FramedQuiverRep.gaugeDimVec` at vertex `i : Q`. -/
@[simp, grind =]
theorem gaugeDimVec_apply (F : FramedQuiverRep.{w, u, v, t, m} k Q W) (i : Q) :
    F.gaugeDimVec i = (Module.finrank k (TauCeti.QuiverRep.vertexSpace k Q F.rep i) : ℤ) :=
  rfl

/-- Framing dimension vector $i \mapsto (\mathrm{rk}_k(W_i) : \mathbb{Z}) \in \mathbb{Z}^Q$ of a
framed quiver representation, using `Module.finrank`. -/
noncomputable def framingDimVec (F : FramedQuiverRep.{w, u, v, t, m} k Q W) : Q → ℤ :=
  let _ := F.rep
  fun i ↦ (Module.finrank k (W i) : ℤ)

/-- Unfolded definition of `Quiver.FramedQuiverRep.framingDimVec`. -/
theorem framingDimVec_def (F : FramedQuiverRep.{w, u, v, t, m} k Q W) :
    F.framingDimVec = fun i ↦ (Module.finrank k (W i) : ℤ) :=
  rfl

/-- Evaluation of `FramedQuiverRep.framingDimVec` at vertex `i : Q`. -/
@[simp, grind =]
theorem framingDimVec_apply (F : FramedQuiverRep.{w, u, v, t, m} k Q W) (i : Q) :
    F.framingDimVec i = (Module.finrank k (W i) : ℤ) :=
  rfl

end Ring

section Field

variable {K : Type w} {Q : Type u} [Field K] [Quiver.{v} Q]
  {W : Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Over a field `K`, `FramedQuiverRep.gaugeDimVec` agrees vertexwise with the integer cast of
`TauCeti.dimVector F.rep`. -/
theorem gaugeDimVec_eq_natCast_dimVector (F : FramedQuiverRep.{w, u, v, t, m} K Q W) :
    F.gaugeDimVec = fun i ↦ (TauCeti.dimVector F.rep i : ℤ) := by
  ext i
  rw [gaugeDimVec_apply, TauCeti.dimVector_apply]
  rfl

end Field

end FramedQuiverRep

section VertexOnlyInvariants

universe u'

variable (Q : Type u') [Fintype Q]

/-- Framing dimension pairing $v \cdot w = \sum_{i \in Q} v(i) w(i)$ of gauge and framing dimension
vectors $v, w \in \mathbb{Z}^Q$. -/
def framingPairing (v w : Q → ℤ) : ℤ :=
  ∑ i : Q, v i * w i

/-- Evaluation of `Quiver.framingPairing` as $\sum_{i \in Q} v(i) w(i)$. -/
@[simp, grind =]
theorem framingPairing_apply (v w : Q → ℤ) :
    framingPairing Q v w = ∑ i : Q, v i * w i :=
  rfl

/-- The framing pairing $v \cdot w = \sum_{i \in Q} v(i) w(i)$ bundled as a $\mathbb{Z}$-bilinear
form on $\mathbb{Z}^Q$. -/
def framingBilinMap : LinearMap.BilinForm ℤ (Q → ℤ) :=
  LinearMap.mk₂ ℤ (framingPairing Q)
    (fun v₁ v₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_assoc, ← Finset.mul_sum])
    (fun v w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_left_comm, ← Finset.mul_sum])

/-- Unfolded definition of `Quiver.framingBilinMap`. -/
theorem framingBilinMap_def (v w : Q → ℤ) :
    framingBilinMap Q v w = ∑ i : Q, v i * w i :=
  rfl

/-- Evaluation of `Quiver.framingBilinMap` in terms of `Quiver.framingPairing`. -/
@[simp, grind =]
theorem framingBilinMap_apply (v w : Q → ℤ) :
    framingBilinMap Q v w = framingPairing Q v w :=
  rfl

/-- Right additivity $v \cdot (w_1 + w_2) = v \cdot w_1 + v \cdot w_2$ of
`Quiver.framingPairing`. -/
theorem framingPairing_add_right (v w₁ w₂ : Q → ℤ) :
    framingPairing Q v (w₁ + w₂) = framingPairing Q v w₁ + framingPairing Q v w₂ := by
  simp only [framingPairing_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left additivity $(v_1 + v_2) \cdot w = v_1 \cdot w + v_2 \cdot w$ of `Quiver.framingPairing`. -/
theorem framingPairing_add_left (v₁ v₂ w : Q → ℤ) :
    framingPairing Q (v₁ + v₂) w = framingPairing Q v₁ w + framingPairing Q v₂ w := by
  simp only [framingPairing_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Dimension $\sum_{i \in Q} v(i)^2$ of the vertex reductive gauge group
$\mathrm{GL}(v) = \prod_{i \in Q} \mathrm{GL}(V_i)$ (and of its Lie algebra $\mathfrak{gl}(v)$). -/
def gaugeDim (v : Q → ℤ) : ℤ :=
  ∑ i : Q, v i * v i

/-- Evaluation of `Quiver.gaugeDim` as $\sum_{i \in Q} v(i) v(i)$. -/
@[simp, grind =]
theorem gaugeDim_apply (v : Q → ℤ) :
    gaugeDim Q v = ∑ i : Q, v i * v i :=
  rfl

private theorem framingPairing_opposite_aux [Fintype Qᵒᵖ] (v w : Q → ℤ) :
    framingPairing Qᵒᵖ (v ∘ unop) (w ∘ unop) = framingPairing Q v w := by
  rw [framingPairing_apply, framingPairing_apply]
  exact Fintype.sum_equiv Opposite.equivToOpposite.symm
    (fun x ↦ (v ∘ unop) x * (w ∘ unop) x) (fun i ↦ v i * w i) (fun _ ↦ rfl)

end VertexOnlyInvariants

section NakajimaInvariants

universe u' v'

variable (Q : Type u') [Quiver.{v'} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Dimension $\sum_{a, b \in Q} \lvert a \longrightarrow b \rvert \cdot (v(a) v(b))$ of the
unframed representation space $\mathrm{Rep}(Q, v)$ of a finite quiver $Q$. -/
def repSpaceDim (v : Q → ℤ) : ℤ :=
  ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (v a * v b)

/-- Evaluation of `Quiver.repSpaceDim` as a double sum over vertex pairs. -/
@[simp, grind =]
theorem repSpaceDim_apply (v : Q → ℤ) :
    repSpaceDim Q v = ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (v a * v b) :=
  rfl

/-- Complex dimension $2(\dim \mathrm{Rep}(Q, v) + v \cdot w)$ of Nakajima's cotangent doubled
framed representation space $\mathbf{M}(v, w)$. -/
def doubledRepDim (v w : Q → ℤ) : ℤ :=
  2 * (repSpaceDim Q v + framingPairing Q v w)

/-- Evaluation of `Quiver.doubledRepDim` as $2(\dim \mathrm{Rep}(Q, v) + v \cdot w)$. -/
@[simp, grind =]
theorem doubledRepDim_apply (v w : Q → ℤ) :
    doubledRepDim Q v w = 2 * (repSpaceDim Q v + framingPairing Q v w) :=
  rfl

/-- Nakajima weight defect $\mathrm{def}_Q(v, w) = v \cdot w - q_Q(v)$, where $q_Q$ is
`TauCeti.titsForm Q`. -/
def nakajimaDefect (v w : Q → ℤ) : ℤ :=
  framingPairing Q v w - TauCeti.titsForm Q v

/-- Evaluation of `Quiver.nakajimaDefect` as $v \cdot w - q_Q(v)$. -/
@[simp, grind =]
theorem nakajimaDefect_apply (v w : Q → ℤ) :
    nakajimaDefect Q v w = framingPairing Q v w - TauCeti.titsForm Q v :=
  rfl

/-- Expected complex dimension $2\,\mathrm{def}_Q(v, w) = 2(v \cdot w - q_Q(v))$ of the Nakajima
quiver variety $\mathfrak{M}_\theta(v, w)$. -/
def nakajimaExpectedDim (v w : Q → ℤ) : ℤ :=
  2 * nakajimaDefect Q v w

/-- Evaluation of `Quiver.nakajimaExpectedDim` as $2\,\mathrm{def}_Q(v, w)$. -/
@[simp, grind =]
theorem nakajimaExpectedDim_apply (v w : Q → ℤ) :
    nakajimaExpectedDim Q v w = 2 * nakajimaDefect Q v w :=
  rfl

/-- Expected real (hyperkähler) dimension $4\,\mathrm{def}_Q(v, w)$ of the Nakajima quiver variety
$\mathfrak{M}_\theta(v, w)$. -/
def nakajimaRealDim (v w : Q → ℤ) : ℤ :=
  4 * nakajimaDefect Q v w

/-- Evaluation of `Quiver.nakajimaRealDim` as $4\,\mathrm{def}_Q(v, w)$. -/
@[simp, grind =]
theorem nakajimaRealDim_apply (v w : Q → ℤ) :
    nakajimaRealDim Q v w = 4 * nakajimaDefect Q v w :=
  rfl

/-! ### Symplectic reduction and Cartan self-pairing identities -/

/-- The Tits quadratic form `TauCeti.titsForm Q v` equals
$\dim \mathrm{GL}(v) - \dim \mathrm{Rep}(Q, v)$. -/
theorem titsForm_eq_gaugeDim_sub_repSpaceDim (v : Q → ℤ) :
    TauCeti.titsForm Q v = gaugeDim Q v - repSpaceDim Q v := by
  rw [TauCeti.titsForm_def, TauCeti.eulerForm_eq_sum_card, gaugeDim_apply, repSpaceDim_apply]

/-- The polarized Tits self-pairing `TauCeti.titsPolarForm Q v v` equals
$2(\dim \mathrm{GL}(v) - \dim \mathrm{Rep}(Q, v))$. -/
theorem titsPolarForm_self_eq_two_mul_gaugeDim_sub_repSpaceDim (v : Q → ℤ) :
    TauCeti.titsPolarForm Q v v = 2 * (gaugeDim Q v - repSpaceDim Q v) := by
  rw [TauCeti.titsPolarForm_def, ← TauCeti.titsForm_def, titsForm_eq_gaugeDim_sub_repSpaceDim]
  ring

/-- Hamiltonian symplectic-reduction formula: the expected complex dimension of
$\mathfrak{M}_\theta(v, w)$ equals
$\dim_{\mathbb{C}} \mathbf{M}(v, w) - 2 \dim \mathrm{GL}(v)$. -/
theorem nakajimaExpectedDim_eq_doubledRepDim_sub_two_gaugeDim (v w : Q → ℤ) :
    nakajimaExpectedDim Q v w = doubledRepDim Q v w - 2 * gaugeDim Q v := by
  rw [nakajimaExpectedDim_apply, nakajimaDefect_apply, doubledRepDim_apply,
    titsForm_eq_gaugeDim_sub_repSpaceDim]
  ring

/-- Kac--Moody weight-space dimension formula: the expected complex dimension of
$\mathfrak{M}_\theta(v, w)$ equals $2(v \cdot w) - (v, v)_Q$. -/
theorem nakajimaExpectedDim_eq_two_framingPairing_sub_titsPolarForm (v w : Q → ℤ) :
    nakajimaExpectedDim Q v w = 2 * framingPairing Q v w - TauCeti.titsPolarForm Q v v := by
  rw [nakajimaExpectedDim_apply, nakajimaDefect_apply, TauCeti.titsPolarForm_def,
    ← TauCeti.titsForm_def]
  ring

/-- Real symplectic-reduction formula: the expected real dimension of $\mathfrak{M}_\theta(v, w)$
equals $2 \dim_{\mathbb{C}} \mathbf{M}(v, w) - 4 \dim \mathrm{GL}(v)$. -/
theorem nakajimaRealDim_eq_two_doubledRepDim_sub_four_gaugeDim (v w : Q → ℤ) :
    nakajimaRealDim Q v w = 2 * doubledRepDim Q v w - 4 * gaugeDim Q v := by
  have h := nakajimaExpectedDim_eq_doubledRepDim_sub_two_gaugeDim Q v w
  rw [nakajimaExpectedDim_apply] at h
  rw [nakajimaRealDim_apply]
  linarith

/-! ### Quadratic gauge-shift expansions -/

/-- Framing shift identity $\mathrm{def}_Q(v, w_1 + w_2) = \mathrm{def}_Q(v, w_1) + v \cdot w_2$. -/
theorem nakajimaDefect_add_right (v w₁ w₂ : Q → ℤ) :
    nakajimaDefect Q v (w₁ + w₂) = nakajimaDefect Q v w₁ + framingPairing Q v w₂ := by
  rw [nakajimaDefect_apply, nakajimaDefect_apply, framingPairing_add_right]
  ring

/-- Quadratic gauge-shift expansion
$\mathrm{def}_Q(v_1 + v_2, w) = \mathrm{def}_Q(v_1, w) + \mathrm{def}_Q(v_2, w) - (v_1, v_2)_Q$. -/
theorem nakajimaDefect_add_left (v₁ v₂ w : Q → ℤ) :
    nakajimaDefect Q (v₁ + v₂) w =
      nakajimaDefect Q v₁ w + nakajimaDefect Q v₂ w - TauCeti.titsPolarForm Q v₁ v₂ := by
  rw [nakajimaDefect_apply, nakajimaDefect_apply, nakajimaDefect_apply,
    framingPairing_add_left, TauCeti.titsForm_add]
  ring

/-- Quadratic gauge-shift expansion for the expected complex dimension:
$2\,\mathrm{def}_Q(v_1 + v_2, w) = 2\,\mathrm{def}_Q(v_1, w) + 2\,\mathrm{def}_Q(v_2, w) -
2(v_1, v_2)_Q$. -/
theorem nakajimaExpectedDim_add_left (v₁ v₂ w : Q → ℤ) :
    nakajimaExpectedDim Q (v₁ + v₂) w =
      nakajimaExpectedDim Q v₁ w + nakajimaExpectedDim Q v₂ w -
        2 * TauCeti.titsPolarForm Q v₁ v₂ := by
  rw [nakajimaExpectedDim_apply, nakajimaExpectedDim_apply, nakajimaExpectedDim_apply,
    nakajimaDefect_add_left]
  ring

/-! ### Orientation invariance under `Qᵒᵖ` -/

section OppositeInvariance

variable [Fintype Qᵒᵖ] [∀ a b : Qᵒᵖ, Fintype (a ⟶ b)]

/-- Reversing all arrows of $Q$ preserves the unframed representation dimension
`Quiver.repSpaceDim`. -/
theorem repSpaceDim_opposite (v : Q → ℤ) :
    repSpaceDim Qᵒᵖ (v ∘ unop) = repSpaceDim Q v := by
  rw [repSpaceDim_apply, repSpaceDim_apply]
  have houter :
      (∑ a : Qᵒᵖ, ∑ b : Qᵒᵖ, (Fintype.card (a ⟶ b) : ℤ) * ((v ∘ unop) a * (v ∘ unop) b)) =
        ∑ a : Q, ∑ b : Q, (Fintype.card (b ⟶ a) : ℤ) * (v a * v b) := by
    refine Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun a ↦ ?_
    refine Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun b ↦ ?_
    have hcard : Fintype.card (a ⟶ b) = Fintype.card (unop b ⟶ unop a) :=
      Fintype.card_congr Quiver.Hom.opEquiv.symm
    change (Fintype.card (a ⟶ b) : ℤ) * (v (unop a) * v (unop b)) =
      (Fintype.card (unop b ⟶ unop a) : ℤ) * (v (unop a) * v (unop b))
    rw [hcard]
  rw [houter, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Reversing all arrows of $Q$ preserves the Tits quadratic form `TauCeti.titsForm`. -/
theorem titsForm_opposite (v : Q → ℤ) :
    TauCeti.titsForm Qᵒᵖ (v ∘ unop) = TauCeti.titsForm Q v := by
  have hgauge : gaugeDim Qᵒᵖ (v ∘ unop) = gaugeDim Q v :=
    framingPairing_opposite_aux Q v v
  rw [titsForm_eq_gaugeDim_sub_repSpaceDim, titsForm_eq_gaugeDim_sub_repSpaceDim,
    hgauge, repSpaceDim_opposite]

/-- Reversing all arrows of $Q$ preserves `Quiver.doubledRepDim`. -/
theorem doubledRepDim_opposite (v w : Q → ℤ) :
    doubledRepDim Qᵒᵖ (v ∘ unop) (w ∘ unop) = doubledRepDim Q v w := by
  rw [doubledRepDim_apply, doubledRepDim_apply, repSpaceDim_opposite,
    framingPairing_opposite_aux]

/-- Reversing all arrows of $Q$ preserves the Nakajima weight defect `Quiver.nakajimaDefect`. -/
theorem nakajimaDefect_opposite (v w : Q → ℤ) :
    nakajimaDefect Qᵒᵖ (v ∘ unop) (w ∘ unop) = nakajimaDefect Q v w := by
  rw [nakajimaDefect_apply, nakajimaDefect_apply, framingPairing_opposite_aux, titsForm_opposite]

/-- Reversing all arrows of $Q$ preserves the expected complex dimension
`Quiver.nakajimaExpectedDim`. -/
theorem nakajimaExpectedDim_opposite (v w : Q → ℤ) :
    nakajimaExpectedDim Qᵒᵖ (v ∘ unop) (w ∘ unop) = nakajimaExpectedDim Q v w := by
  rw [nakajimaExpectedDim_apply, nakajimaExpectedDim_apply, nakajimaDefect_opposite]

end OppositeInvariance

/-! ### Vector-space `Module.finrank` bridges over fields -/

/-- Over a field $K$, for any vertexwise finite-dimensional quiver representation $V$ of a finite
quiver $Q$, `Quiver.repSpaceDim` on its cast dimension vector equals the `Module.finrank` of the
product arrow-homomorphism space
$\prod_{a, b \in Q} \prod_{e : a \longrightarrow b} \mathrm{Hom}_K(V_a, V_b)$. -/
theorem repSpaceDim_dimVector_eq_finrank.{w', t'} {K : Type w'} [Field K]
    (V : TauCeti.QuiverRep.{w', u', v', t'} K Q)
    [∀ i : Q, FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K Q V i)] :
    repSpaceDim Q (fun i ↦ (TauCeti.dimVector V i : ℤ)) =
      (Module.finrank K
        (∀ (a b : Q) (_ : a ⟶ b),
          TauCeti.QuiverRep.vertexSpace K Q V a →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K Q V b) : ℤ) := by
  classical
  rw [Module.finrank_pi_fintype K, Nat.cast_sum, repSpaceDim_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Module.finrank_pi_fintype K, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Module.finrank_pi_fintype K, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_linearMap K K, Nat.cast_mul, Nat.cast_mul,
    TauCeti.dimVector_apply, TauCeti.dimVector_apply]
  rfl

omit [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Over a field $K$, for any vertexwise finite-dimensional doubled framed representation $F$ of a
quiver $Q$ with finite vertex set and finite-dimensional framing spaces $W_i$,
`Quiver.framingPairing F.gaugeDimVec F.framingDimVec` equals the `Module.finrank` of
$\prod_{i \in Q} \mathrm{Hom}_K(W_i, V_i)$. -/
theorem framingPairing_dimVec_eq_finrank.{w', t', m'} {K : Type w'} [Field K]
    (W : Q → Type m') [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]
    (F : FramedQuiverRep.{w', u', v', t', m'} K Q W)
    [∀ i : Q, FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K Q F.rep i)] :
    framingPairing Q F.gaugeDimVec F.framingDimVec =
      (Module.finrank K
        (∀ i : Q, W i →ₗ[K] TauCeti.QuiverRep.vertexSpace K Q F.rep i) : ℤ) := by
  classical
  rw [Module.finrank_pi_fintype K, Nat.cast_sum, framingPairing_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_linearMap K K, Nat.cast_mul, mul_comm]
  rfl

omit [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Over a field $K$, for any vertexwise finite-dimensional quiver representation $V$ of a quiver
$Q$ with finite vertex set, `Quiver.gaugeDim` on its cast dimension vector equals the
`Module.finrank` of the gauge Lie algebra $\prod_{i \in Q} \mathrm{End}_K(V_i)$. -/
theorem gaugeDim_dimVector_eq_finrank.{w', t'} {K : Type w'} [Field K]
    (V : TauCeti.QuiverRep.{w', u', v', t'} K Q)
    [∀ i : Q, FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K Q V i)] :
    gaugeDim Q (fun i ↦ (TauCeti.dimVector V i : ℤ)) =
      (Module.finrank K
        (∀ i : Q, Module.End K (TauCeti.QuiverRep.vertexSpace K Q V i)) : ℤ) := by
  classical
  rw [Module.finrank_pi_fintype K, Nat.cast_sum, gaugeDim_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_linearMap K K, Nat.cast_mul, TauCeti.dimVector_apply]
  rfl

end NakajimaInvariants

section KroneckerEvaluation

open TauCeti.Quiver

/-- On the two-arrow Kronecker quiver `TauCeti.Quiver.Kronecker Bool` at gauge dimension vector
$v = (1, 1)$, the Tits quadratic form vanishes: $q_Q(1) = 0$. -/
theorem kroneckerBool_titsForm_one :
    TauCeti.titsForm (Kronecker Bool) 1 = 0 := by
  rw [Kronecker.titsForm_one]
  norm_num

/-- On `TauCeti.Quiver.Kronecker Bool` with $v = (1, 1)$ and $w = (2, 2)$, the framing pairing
evaluates to $v \cdot w = 4$. -/
theorem kroneckerBool_framingPairing_one_two :
    framingPairing (Kronecker Bool) 1 2 = 4 := by
  rw [framingPairing_apply, Kronecker.sum_univ]
  norm_num

/-- On `TauCeti.Quiver.Kronecker Bool` with $v = (1, 1)$ and $w = (2, 2)$, the Nakajima weight
defect evaluates to $\mathrm{def}_Q(1, 2) = 4$. -/
theorem kroneckerBool_nakajimaDefect_one_two :
    nakajimaDefect (Kronecker Bool) 1 2 = 4 := by
  rw [nakajimaDefect_apply, kroneckerBool_framingPairing_one_two, kroneckerBool_titsForm_one]
  norm_num

/-- On `TauCeti.Quiver.Kronecker Bool` with $v = (1, 1)$ and $w = (2, 2)$, the expected complex
dimension of the Nakajima quiver variety evaluates to $2\,\mathrm{def}_Q(1, 2) = 8$. -/
theorem kroneckerBool_nakajimaExpectedDim_one_two :
    nakajimaExpectedDim (Kronecker Bool) 1 2 = 8 := by
  rw [nakajimaExpectedDim_apply, kroneckerBool_nakajimaDefect_one_two]
  norm_num

/-- Negative-dimension witness: on `TauCeti.Quiver.Kronecker Bool` with gauge vector
$e_{\mathrm{src}}$ and zero framing $w = 0$, the Nakajima weight defect is $-1$ and the expected
complex dimension is $-2$. -/
theorem kroneckerBool_nakajimaExpectedDim_single_zero :
    nakajimaExpectedDim (Kronecker Bool) (Pi.single Kronecker.src 1) 0 = -2 := by
  rw [nakajimaExpectedDim_apply, nakajimaDefect_apply, framingPairing_apply, TauCeti.titsForm_def,
    Kronecker.eulerForm_apply]
  simp [Kronecker.src_ne_tgt.symm]

/-- Non-degeneracy witness: over any nontrivial ring $k$ and nonempty quiver $Q$, there exist
distinct doubled framed representations `F₁ ≠ F₀` of `Q` with vertex framing spaces `W _ := k`,
where `F₁` has non-zero incoming and outgoing framing maps. -/
theorem exists_framedQuiverRep_ne {k : Type w} {Q : Type u} [Ring k] [Nontrivial k]
    [Quiver.{v} Q] [Nonempty Q] :
    ∃ F₀ F₁ : FramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k),
      F₁ ≠ F₀ ∧ ∃ i : Q, F₁.inMap i ≠ 0 ∧ F₁.outMap i ≠ 0 := by
  let R : TauCeti.QuiverRep.{w, u, v, w} k Q := (Functor.const (Paths Q)).obj (ModuleCat.of k k)
  let F₀ : FramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k) := ⟨R, fun _ ↦ 0, fun _ ↦ 0⟩
  let F₁ : FramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k) :=
    ⟨R, fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id⟩
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hid_ne : (LinearMap.id : k →ₗ[k] k) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : k) ≠ 0) (by simpa using LinearMap.congr_fun h (1 : k))
  refine ⟨F₀, F₁, fun h ↦ ?_, q, hid_ne, hid_ne⟩
  exact hid_ne (congrFun (eq_of_heq (by rw [h] : HEq F₁.inMap F₀.inMap)) q)

end KroneckerEvaluation

end Quiver

end FramedQuiverRepresentations
