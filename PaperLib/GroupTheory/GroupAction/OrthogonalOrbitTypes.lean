module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Closed Orthogonal Subgroups, Finite Orbit Types, and Orbit-Concentration Splitting

This module develops the topological and Lie-theoretic orbit-type theory of closed subgroups
`G ≤ Matrix.orthogonalGroup n ℝ` acting isometrically on `EuclideanSpace ℝ n` for an arbitrary
finite index type `n`:

1. **Action, orbits, isotropy, and conjugacy**: `Matrix.orthogonalGroup.act` acts on
   `EuclideanSpace ℝ n` via `Matrix.UnitaryGroup.toLinearIsometryEquiv` with joint continuity
   (`Matrix.orthogonalGroup.continuous_act`), compact closed-subgroup orbits, closed isotropy
   subgroups, equivariant conjugation of stabilizers, and the `ENat.card` orbit-stabilizer identity
   (`Matrix.orthogonalGroup.orbit_card_eq_index`).
2. **Descending chain condition**: every antitone sequence of closed subgroups of
   `Matrix.orthogonalGroup n ℝ` stabilizes
   (`Matrix.orthogonalGroup.exists_stabilizes_of_antitone_isClosed`).
3. **Mostow–Montgomery–Yang finite orbit types**: for any closed `G ≤ Matrix.orthogonalGroup n ℝ`,
   finitely many closed subgroups of `G` represent all `G`-conjugacy classes of isotropy subgroups
   on `EuclideanSpace ℝ n` (`Matrix.orthogonalGroup.exists_finite_isotropy_representatives`).
4. **Compact self-conjugacy rigidity and Bartsch orbit-concentration splitting**: any closed
   subgroup `H` with `g H g⁻¹ ≤ H` satisfies equality
   (`Matrix.orthogonalGroup.map_conj_eq_of_le_of_isClosed`), yielding subsequential orbit
   concentration with constant stabilizer and diverging distinct-coset translates
   (`Matrix.orthogonalGroup.exists_subseq_orbit_splitting`).
5. **Base-case and sharpness witnesses**: trivial subgroup `G = ⊥`, order-`4` cyclic subgroup on
   `Fin 2`, and a non-closed Pythagorean rotation chain on `Fin 2`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Matrix.orthogonalGroup.act`, `Matrix.orthogonalGroup.continuous_act`,
  `Matrix.orthogonalGroup.orbit`, `Matrix.orthogonalGroup.isCompact_orbit`,
  `Matrix.orthogonalGroup.isotropy`, `Matrix.orthogonalGroup.isClosed_isotropy`,
  `Matrix.orthogonalGroup.orbit_card_eq_index`, `Matrix.orthogonalGroup.IsConjugateIn`
- `Matrix.orthogonalGroup.exists_stabilizes_of_antitone_isClosed`
- `Matrix.orthogonalGroup.exists_finite_isotropy_representatives`
- `Matrix.orthogonalGroup.map_conj_eq_of_le_of_isClosed`,
  `Matrix.orthogonalGroup.exists_subseq_orbit_splitting`
- `Matrix.orthogonalGroup.orbit_bot`, `Matrix.orthogonalGroup.isotropy_bot`,
  `Matrix.orthogonalGroup.subseq_orbit_splitting_bot`,
  `Matrix.orthogonalGroup.exists_isClosed_cyclic_orbit_card_four_finTwo`,
  `Matrix.orthogonalGroup.exists_antitone_not_isClosed_not_stabilizes_finTwo`
-/

public section

noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace Matrix.orthogonalGroup

section ActionOrbitIsotropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Isometric linear action of `Matrix.orthogonalGroup n ℝ` on `EuclideanSpace ℝ n` via
`Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
def act (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv g x

theorem act_def :
    act (n := n) = fun g x ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g x := by
  rfl

@[simp]
theorem act_apply (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) (i : n) :
    act g x i = ∑ j, (g : Matrix n n ℝ) i j * x j := by
  simp [act, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]

private theorem act_eq_toEuclideanCLM (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    act g x = Matrix.toEuclideanCLM (𝕜 := ℝ) (g : Matrix n n ℝ) x := by
  ext i; rw [act_apply, Matrix.toEuclideanCLM_apply_apply]

@[simp]
theorem act_one (x : EuclideanSpace ℝ n) : act (1 : Matrix.orthogonalGroup n ℝ) x = x := by
  simp [act]

@[simp]
theorem act_mul (g h : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    act (g * h) x = act g (act h x) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply g h x

@[simp]
theorem act_inv_act (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp]
theorem act_act_inv (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

@[simp]
theorem norm_act (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    ‖act g x‖ = ‖x‖ :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv g).norm_map x

@[simp]
theorem inner_act (g : Matrix.orthogonalGroup n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪act g x, act g y⟫ = ⟪x, y⟫ :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv g).inner_map_map x y

@[simp]
theorem act_zero (g : Matrix.orthogonalGroup n ℝ) : act g (0 : EuclideanSpace ℝ n) = 0 :=
  map_zero (Matrix.UnitaryGroup.toLinearIsometryEquiv g)

@[simp]
theorem act_add (g : Matrix.orthogonalGroup n ℝ) (x y : EuclideanSpace ℝ n) :
    act g (x + y) = act g x + act g y :=
  map_add (Matrix.UnitaryGroup.toLinearIsometryEquiv g) x y

@[simp]
theorem act_sub (g : Matrix.orthogonalGroup n ℝ) (x y : EuclideanSpace ℝ n) :
    act g (x - y) = act g x - act g y :=
  map_sub (Matrix.UnitaryGroup.toLinearIsometryEquiv g) x y

@[simp]
theorem act_neg (g : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    act g (-x) = -act g x :=
  map_neg (Matrix.UnitaryGroup.toLinearIsometryEquiv g) x

@[simp]
theorem act_smul (g : Matrix.orthogonalGroup n ℝ) (r : ℝ) (x : EuclideanSpace ℝ n) :
    act g (r • x) = r • act g x :=
  map_smul (Matrix.UnitaryGroup.toLinearIsometryEquiv g) r x

/-- Joint continuity of the orthogonal action `Matrix.orthogonalGroup.act`. -/
theorem continuous_act :
    Continuous fun p : Matrix.orthogonalGroup n ℝ × EuclideanSpace ℝ n ↦ act p.1 p.2 :=
  (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous).comp
    ((((Matrix.continuous_toEuclideanCLM (ι := n) (𝕜 := ℝ)).comp continuous_subtype_val).comp
      continuous_fst).prodMk continuous_snd)).congr fun p ↦ (act_eq_toEuclideanCLM p.1 p.2).symm

/-- The orbit of `x : EuclideanSpace ℝ n` under a subgroup `G ≤ Matrix.orthogonalGroup n ℝ`. -/
def orbit (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    Set (EuclideanSpace ℝ n) :=
  {y | ∃ g ∈ G, act g x = y}

theorem orbit_def (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    orbit G x = {y | ∃ g ∈ G, act g x = y} := by rfl

@[simp]
theorem mem_orbit_iff {G : Subgroup (Matrix.orthogonalGroup n ℝ)} {x y : EuclideanSpace ℝ n} :
    y ∈ orbit G x ↔ ∃ g ∈ G, act g x = y := by rfl

theorem act_mem_orbit {G : Subgroup (Matrix.orthogonalGroup n ℝ)} {g : Matrix.orthogonalGroup n ℝ}
    (hg : g ∈ G) (x : EuclideanSpace ℝ n) : act g x ∈ orbit G x :=
  ⟨g, hg, rfl⟩

theorem self_mem_orbit (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    x ∈ orbit G x :=
  ⟨1, G.one_mem, act_one x⟩

/-- Orbits of closed subgroups of `Matrix.orthogonalGroup n ℝ` are compact. -/
theorem isCompact_orbit {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ))) (x : EuclideanSpace ℝ n) :
    IsCompact (orbit G x) := by
  have heq : orbit G x = (fun g : Matrix.orthogonalGroup n ℝ ↦ act g x) '' (G : Set _) := by
    ext y; simp [mem_orbit_iff]
  rw [heq]
  exact hG.isCompact.image (continuous_act.comp (continuous_id.prodMk continuous_const))

/-- The isotropy (stabilizer) subgroup in `G` of a vector `x : EuclideanSpace ℝ n`. -/
def isotropy (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    Subgroup (Matrix.orthogonalGroup n ℝ) where
  carrier := {g | g ∈ G ∧ act g x = x}
  one_mem' := ⟨G.one_mem, act_one x⟩
  mul_mem' ha hb := ⟨G.mul_mem ha.1 hb.1, by rw [act_mul, hb.2, ha.2]⟩
  inv_mem' {g} ha := ⟨G.inv_mem ha.1, by simpa [act_inv_act] using congrArg (act g⁻¹) ha.2.symm⟩

theorem isotropy_def (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    (isotropy G x : Set (Matrix.orthogonalGroup n ℝ)) = {g | g ∈ G ∧ act g x = x} := by rfl

@[simp]
theorem mem_isotropy_iff {G : Subgroup (Matrix.orthogonalGroup n ℝ)} {x : EuclideanSpace ℝ n}
    {g : Matrix.orthogonalGroup n ℝ} :
    g ∈ isotropy G x ↔ g ∈ G ∧ act g x = x := by rfl

theorem isotropy_le (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    isotropy G x ≤ G :=
  fun _ hg ↦ hg.1

@[simp]
theorem isotropy_zero (G : Subgroup (Matrix.orthogonalGroup n ℝ)) :
    isotropy G (0 : EuclideanSpace ℝ n) = G := by
  ext g; simp

theorem isotropy_smul {G : Subgroup (Matrix.orthogonalGroup n ℝ)} {r : ℝ} (hr : r ≠ 0)
    (x : EuclideanSpace ℝ n) : isotropy G (r • x) = isotropy G x := by
  ext g; simp only [mem_isotropy_iff, act_smul, smul_right_inj hr]

theorem isotropy_act {G : Subgroup (Matrix.orthogonalGroup n ℝ)} {g : Matrix.orthogonalGroup n ℝ}
    (hg : g ∈ G) (x : EuclideanSpace ℝ n) :
    isotropy G (act g x) = (isotropy G x).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [mem_isotropy_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hhG, hfix⟩
    exact ⟨g⁻¹ * h * g, ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) hhG) hg, by
      rw [act_mul, act_mul, hfix, act_inv_act]⟩, by group⟩
  · rintro ⟨k, ⟨hkG, hkfix⟩, rfl⟩
    exact ⟨G.mul_mem (G.mul_mem hg hkG) (G.inv_mem hg), by
      rw [act_mul, act_mul, act_inv_act, hkfix]⟩

/-- Isotropy subgroups of closed subgroups of `Matrix.orthogonalGroup n ℝ` are closed. -/
theorem isClosed_isotropy {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ))) (x : EuclideanSpace ℝ n) :
    IsClosed (isotropy G x : Set (Matrix.orthogonalGroup n ℝ)) := by
  have heq : (isotropy G x : Set (Matrix.orthogonalGroup n ℝ)) =
      (G : Set _) ∩ (fun g ↦ act g x) ⁻¹' {x} := by ext g; simp
  rw [heq]
  exact hG.inter (isClosed_singleton.preimage
    (continuous_act.comp (continuous_id.prodMk continuous_const)))

/-- Orbit-stabilizer cardinality identity for `Matrix.orthogonalGroup.orbit` and
`Matrix.orthogonalGroup.isotropy`. -/
theorem orbit_card_eq_index (G : Subgroup (Matrix.orthogonalGroup n ℝ)) (x : EuclideanSpace ℝ n) :
    ENat.card (orbit G x) = ENat.card (G ⧸ (isotropy G x).subgroupOf G) := by
  let f : G ⧸ (isotropy G x).subgroupOf G → orbit G x :=
    Quotient.lift (fun g : G ↦ (⟨act g.1 x, act_mem_orbit g.2 x⟩ : orbit G x)) fun a b hab ↦ by
      ext1
      have hmem : (a⁻¹ * b : G) ∈ (isotropy G x).subgroupOf G := QuotientGroup.leftRel_apply.mp hab
      have hfix : act (a.1⁻¹ * b.1) x = x := (mem_isotropy_iff.mp hmem).2
      calc act a.1 x = act a.1 (act (a.1⁻¹ * b.1) x) := by rw [hfix]
        _ = act b.1 x := by rw [← act_mul, mul_inv_cancel_left]
  refine (ENat.card_congr (Equiv.ofBijective f
    ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨y, g, hg, hy⟩ ↦ ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext hy⟩⟩)).symm
  induction q₁ using Quotient.inductionOn' with | h a =>
  induction q₂ using Quotient.inductionOn' with | h b =>
  refine QuotientGroup.eq.mpr ⟨(a⁻¹ * b).2, ?_⟩
  have hab : act a.1 x = act b.1 x := congrArg Subtype.val hq
  change act (a.1⁻¹ * b.1) x = x
  rw [act_mul, ← hab, act_inv_act]

/-- Two subgroups `H₁, H₂` are conjugate inside `G` when `H₂ = g H₁ g⁻¹` for some `g ∈ G`. -/
def IsConjugateIn (G H₁ H₂ : Subgroup (Matrix.orthogonalGroup n ℝ)) : Prop :=
  ∃ g ∈ G, H₂ = H₁.map (MulAut.conj g).toMonoidHom

theorem isConjugateIn_def (G H₁ H₂ : Subgroup (Matrix.orthogonalGroup n ℝ)) :
    IsConjugateIn G H₁ H₂ = ∃ g ∈ G, H₂ = H₁.map (MulAut.conj g).toMonoidHom := by rfl

@[simp]
theorem isConjugateIn_iff {G H₁ H₂ : Subgroup (Matrix.orthogonalGroup n ℝ)} :
    IsConjugateIn G H₁ H₂ ↔ ∃ g ∈ G, H₂ = H₁.map (MulAut.conj g).toMonoidHom := by rfl

private theorem map_conj_one (H : Subgroup (Matrix.orthogonalGroup n ℝ)) :
    H.map (MulAut.conj (1 : Matrix.orthogonalGroup n ℝ)).toMonoidHom = H := by
  rw [show (MulAut.conj (1 : Matrix.orthogonalGroup n ℝ)).toMonoidHom = MonoidHom.id _ from
    MonoidHom.ext fun _ ↦ by simp, Subgroup.map_id]

private theorem map_conj_mul (H : Subgroup (Matrix.orthogonalGroup n ℝ))
    (g₂ g₁ : Matrix.orthogonalGroup n ℝ) :
    H.map (MulAut.conj (g₂ * g₁)).toMonoidHom =
      (H.map (MulAut.conj g₁).toMonoidHom).map (MulAut.conj g₂).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1
  exact MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply, mul_assoc]

theorem IsConjugateIn.refl {G H : Subgroup (Matrix.orthogonalGroup n ℝ)} :
    IsConjugateIn G H H :=
  ⟨1, G.one_mem, (map_conj_one H).symm⟩

theorem IsConjugateIn.symm {G H₁ H₂ : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (h : IsConjugateIn G H₁ H₂) : IsConjugateIn G H₂ H₁ := by
  rcases h with ⟨g, hg, rfl⟩
  exact ⟨g⁻¹, G.inv_mem hg, by rw [← map_conj_mul, inv_mul_cancel, map_conj_one]⟩

theorem IsConjugateIn.trans {G H₁ H₂ H₃ : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (h₁₂ : IsConjugateIn G H₁ H₂) (h₂₃ : IsConjugateIn G H₂ H₃) :
    IsConjugateIn G H₁ H₃ := by
  rcases h₁₂ with ⟨g₁, hg₁, rfl⟩; rcases h₂₃ with ⟨g₂, hg₂, rfl⟩
  exact ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, (map_conj_mul H₁ g₂ g₁).symm⟩

theorem IsConjugateIn.mono {G₁ G₂ H₁ H₂ : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG : G₁ ≤ G₂) (h : IsConjugateIn G₁ H₁ H₂) : IsConjugateIn G₂ H₁ H₂ := by
  rcases h with ⟨g, hg, heq⟩; exact ⟨g, hG hg, heq⟩

theorem isConjugateIn_isotropy_act {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    {g : Matrix.orthogonalGroup n ℝ} (hg : g ∈ G) (x : EuclideanSpace ℝ n) :
    IsConjugateIn G (isotropy G x) (isotropy G (act g x)) :=
  ⟨g, hg, isotropy_act hg x⟩

private theorem isCompact_of_isClosed_orthogonal {K : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup n ℝ))) :
    IsCompact (K : Set (Matrix.orthogonalGroup n ℝ)) :=
  hK.isCompact

private theorem compactSpace_orthogonal : CompactSpace (Matrix.orthogonalGroup n ℝ) :=
  inferInstance

private theorem isTopologicalGroup_orthogonal :
    IsTopologicalGroup (Matrix.orthogonalGroup n ℝ) :=
  inferInstance

private theorem firstCountableTopology_orthogonal :
    FirstCountableTopology (Matrix.orthogonalGroup n ℝ) := by
  have : FirstCountableTopology (Matrix n n ℝ) :=
    inferInstanceAs (FirstCountableTopology (n → n → ℝ))
  exact Topology.IsInducing.subtypeVal.firstCountableTopology

end ActionOrbitIsotropy

section MatrixLieHelpers

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem toUnits_injective :
    Function.Injective (Unitary.toUnits : Matrix.orthogonalGroup n ℝ → (Matrix n n ℝ)ˣ) :=
  fun _ _ hab ↦ Subtype.ext (congrArg Units.val hab)

private theorem isCompact_map_toUnits {K : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup n ℝ))) :
    IsCompact ((K.map Unitary.toUnits : Subgroup (Matrix n n ℝ)ˣ) : Set (Matrix n n ℝ)ˣ) := by
  simpa only [Subgroup.coe_map] using
    (isCompact_of_isClosed_orthogonal hK).image (Unitary.continuous_toUnits (M := Matrix n n ℝ))

private theorem isClosed_map_toUnits {K : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup n ℝ))) :
    IsClosed ((K.map Unitary.toUnits : Subgroup (Matrix n n ℝ)ˣ) : Set (Matrix n n ℝ)ˣ) := by
  let _ : T2Space (Matrix n n ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix n n ℝ) ∞
  exact (isCompact_map_toUnits hK).isClosed

private theorem exists_stabilizes_of_antitone_isClosed_aux
    (H : ℕ → Subgroup (Matrix.orthogonalGroup n ℝ)) (hanti : Antitone H)
    (hclosed : ∀ k, IsClosed (H k : Set (Matrix.orthogonalGroup n ℝ))) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, H k = H k₀ := by
  let _ : T2Space (Matrix n n ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix n n ℝ) ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ) :=
    (unitsLieAlgebraEquiv (R := Matrix n n ℝ)).symm.finiteDimensional
  let H' : ℕ → Subgroup (Matrix n n ℝ)ˣ := fun k ↦ (H k).map Unitary.toUnits
  have hclosed' : ∀ k, IsClosed (H' k : Set (Matrix n n ℝ)ˣ) := fun k ↦
    isClosed_map_toUnits (hclosed k)
  let Lsub : ℕ → Submodule ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ) :=
    fun k ↦ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (H' k)).toSubmodule
  have hL_anti : Antitone Lsub := fun _ _ hab ↦
    TauCeti.Lie.lieSubalgebraOfSubgroup_mono (Subgroup.map_mono (hanti hab))
  obtain ⟨k₀, hk₀⟩ := WellFoundedLT.antitone_chain_condition
    (f := fun k ↦ Module.finrank ℝ (Lsub k)) (fun _ _ hab ↦ Submodule.finrank_mono (hL_anti hab))
  have hLie_eq : ∀ k ≥ k₀,
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (H' k) =
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (H' k₀) := fun k hk ↦ by
    have hsub := Submodule.eq_of_le_of_finrank_eq (hL_anti hk) (hk₀ k hk).symm
    ext X; exact SetLike.ext_iff.mp hsub X
  obtain ⟨U, hU, hUH'⟩ :=
    TauCeti.Lie.exists_mem_nhds_one_iff_exists_mem_lieSubalgebraOfSubgroup_and_lieExp_eq_of_isClosed
      (I := 𝓘(ℝ, Matrix n n ℝ)) (hclosed' k₀)
  let Hopen : Subgroup (H' k₀) := Subgroup.closure {z : H' k₀ | (z : (Matrix n n ℝ)ˣ) ∈ U}
  have hHopen_le : ∀ k ≥ k₀, Hopen ≤ (H' k).subgroupOf (H' k₀) := fun k hk ↦ by
    rw [Subgroup.closure_le]
    intro z hz
    obtain ⟨X, hX, hXz⟩ := (hUH' z.1 hz).mp z.2
    rw [← hLie_eq k hk] at hX
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, ← hXz]
    exact TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup (hclosed' k) hX
  have hHopen_open : IsOpen (Hopen : Set (H' k₀)) := by
    refine Subgroup.isOpen_of_mem_nhds Hopen (g := 1) ?_
    refine Filter.mem_of_superset ?_ Subgroup.subset_closure
    rw [nhds_subtype_eq_comap]
    exact ⟨U, hU, fun _ hx ↦ hx⟩
  let _ : CompactSpace (H' k₀) := isCompact_iff_compactSpace.mp (isCompact_map_toUnits (hclosed k₀))
  have _ : DiscreteTopology ((H' k₀) ⧸ Hopen) := QuotientGroup.discreteTopology hHopen_open
  let _ : Finite ((H' k₀) ⧸ Hopen) := finite_of_compact_of_discrete
  let S : ℕ → Set ((H' k₀) ⧸ Hopen) := fun m ↦
    QuotientGroup.mk '' (((H' (k₀ + m)).subgroupOf (H' k₀) : Subgroup (H' k₀)) : Set (H' k₀))
  have hS_anti : Antitone S := fun _ _ hab ↦ Set.image_mono fun _ hz ↦
    Subgroup.mem_subgroupOf.mpr (Subgroup.map_mono (hanti (Nat.add_le_add_left hab k₀)) hz)
  obtain ⟨m₀, hm₀⟩ := WellFoundedLT.antitone_chain_condition
    (f := fun m ↦ (S m).ncard) (fun _ _ hab ↦ Set.ncard_le_ncard (hS_anti hab))
  refine ⟨k₀ + m₀, fun k hk ↦ Subgroup.map_injective toUnits_injective ?_⟩
  have hS_eq : S (k - k₀) = S m₀ :=
    Set.eq_of_subset_of_ncard_le (hS_anti (by omega)) (by rw [hm₀ (k - k₀) (by omega)])
  have hmem : ∀ m (z : H' k₀), z ∈ (H' (k₀ + m)).subgroupOf (H' k₀) ↔ QuotientGroup.mk z ∈ S m :=
    fun m z ↦ ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ by
      simpa using ((H' (k₀ + m)).subgroupOf (H' k₀)).mul_mem hw
        (hHopen_le (k₀ + m) (Nat.le_add_right k₀ m) (QuotientGroup.eq.mp hwz))⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx₀ : x ∈ H' k₀ := Subgroup.map_mono (hanti (by omega)) hx
    have h1 : (⟨x, hx₀⟩ : H' k₀) ∈ (H' (k₀ + (k - k₀))).subgroupOf (H' k₀) := by
      rwa [Nat.add_sub_of_le (by omega)]
    exact Subgroup.mem_subgroupOf.mp ((hmem m₀ _).mpr (hS_eq ▸ (hmem (k - k₀) _).mp h1))
  · have hx₀ : x ∈ H' k₀ := Subgroup.map_mono (hanti (Nat.le_add_right k₀ m₀)) hx
    have h1 := (hmem (k - k₀) ⟨x, hx₀⟩).mpr (hS_eq.symm ▸ (hmem m₀ ⟨x, hx₀⟩).mp hx)
    rwa [Nat.add_sub_of_le (by omega)] at h1

private theorem inner_toEuclideanCLM_self_eq_zero_of_skew {A : Matrix n n ℝ} (hA : Aᴴ = -A)
    (y : EuclideanSpace ℝ n) : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A y, y⟫ = 0 := by
  have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A y, y⟫ =
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) Aᴴ y⟫ := by
    rw [← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right]
  rw [hA, map_neg, neg_apply, inner_neg_right, real_inner_comm y] at h1
  linarith [real_inner_comm (Matrix.toEuclideanCLM (𝕜 := ℝ) A y) y]

private def matApplyCLM (u : EuclideanSpace ℝ n) : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M u
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

private theorem matApplyCLM_apply (u : EuclideanSpace ℝ n) (M : Matrix n n ℝ) :
    matApplyCLM u M = Matrix.toEuclideanCLM (𝕜 := ℝ) M u :=
  rfl

private theorem exp_neg_sub_one_bigO :
    (fun A : Matrix n n ℝ ↦ NormedSpace.exp (-A) - 1 - (-A)) =O[𝓝 0] fun A ↦ ‖A‖ ^ 2 := by
  have h3neg : (fun A : Matrix n n ℝ ↦
      NormedSpace.exp (-A) - (1 + (-A) + (2⁻¹ : ℝ) • (-A) ^ 2)) =O[𝓝 0] fun A ↦ ‖A‖ ^ 3 := by
    have hneg : Tendsto (fun A : Matrix n n ℝ ↦ -A) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : Matrix n n ℝ)
    simpa [Function.comp_def] using (NormedSpace.isBigO_exp_sub_quadratic ℝ).comp_tendsto hneg
  have h3_le2 : (fun A : Matrix n n ℝ ↦ ‖A‖ ^ 3) =O[𝓝 (0 : Matrix n n ℝ)] fun A ↦ ‖A‖ ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix n n ℝ) zero_lt_one] with A hA
    have hA1 : ‖A‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hA : ‖A‖ < 1).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith [sq_nonneg ‖A‖]
  have hquad : (fun A : Matrix n n ℝ ↦ (2⁻¹ : ℝ) • (-A) ^ 2) =O[𝓝 0] fun A ↦ ‖A‖ ^ 2 :=
    Asymptotics.isBigO_iff.mpr ⟨2⁻¹, Filter.Eventually.of_forall fun A ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by simpa [sq] using norm_mul_le (-A) (-A)) (by positivity)⟩
  exact ((h3neg.trans h3_le2).add hquad).congr'
    (Filter.Eventually.of_forall fun _ ↦ by abel_nf) (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem exists_min_orth_slice {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ))) (u v : EuclideanSpace ℝ n) :
    ∃ g₀ ∈ G, ‖act g₀ v - u‖ ≤ ‖v - u‖ ∧
      ∀ X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (G.map Unitary.toUnits),
        ⟪act g₀ v - u,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.Lie.unitsLieAlgebraLieEquiv X) u⟫ = 0 := by
  let _ : CompactSpace (Matrix.orthogonalGroup n ℝ) := compactSpace_orthogonal
  let _ : T2Space (Matrix n n ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix n n ℝ) ∞
  let G' : Subgroup (Matrix n n ℝ)ˣ := G.map Unitary.toUnits
  have hG' : IsClosed (G' : Set (Matrix n n ℝ)ˣ) := isClosed_map_toUnits hG
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)
  have hcont : Continuous fun g : Matrix.orthogonalGroup n ℝ ↦ ‖act g v - u‖ ^ 2 :=
    (((continuous_act.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const).norm).pow 2
  obtain ⟨g₀, hg₀G, hg₀min⟩ := hG.isCompact.exists_isMinOn ⟨1, G.one_mem⟩ hcont.continuousOn
  refine ⟨g₀, hg₀G, by
    have h1 : ‖act g₀ v - u‖ ^ 2 ≤ ‖act 1 v - u‖ ^ 2 := hg₀min G.one_mem
    rw [act_one] at h1
    nlinarith [norm_nonneg (act g₀ v - u), norm_nonneg (v - u)], fun X hX ↦ ?_⟩
  set w := act g₀ v
  set A := e X
  have hG'_unit : G' ≤ unitarySubgroup (Matrix n n ℝ)ˣ := by
    rintro _ ⟨g, _, rfl⟩; exact TauCeti.mem_unitary_units_iff.mpr g.2
  have hAskew : Aᴴ = -A :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg
      A).mp (by
        rw [LieEquiv.symm_apply_apply]
        exact TauCeti.Lie.lieSubalgebraOfSubgroup_mono hG'_unit hX)
  have hexpG : ∀ t : ℝ, TauCeti.expUnit (t • A) ∈ G' := by
    have hX' : e.symm A ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) G' := by
      rw [LieEquiv.symm_apply_apply]; exact hX
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff hG' A).mp hX'
  have hmin0 : IsLocalMin
      (fun t : ℝ ↦ ‖matApplyCLM w (NormedSpace.exp (t • A)) - u‖ ^ 2) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      obtain ⟨ht, htG, hht⟩ := hexpG t
      have hcoe : (ht : Matrix n n ℝ) = NormedSpace.exp (t • A) := by
        simpa [TauCeti.expUnit_coe] using congrArg Units.val hht
      have hval : matApplyCLM w (NormedSpace.exp (t • A)) = act (ht * g₀) v := by
        rw [matApplyCLM_apply, ← hcoe, ← act_eq_toEuclideanCLM, ← act_mul]
      simpa [hval, w, matApplyCLM_apply] using hg₀min (G.mul_mem htG hg₀G)
  have hderiv : HasDerivAt (fun t : ℝ ↦ matApplyCLM w (NormedSpace.exp (t • A)) - u)
      (matApplyCLM w A) 0 :=
    ((matApplyCLM w).hasFDerivAt.comp_hasDerivAt 0
      (by simpa using hasDerivAt_exp_smul_const A (0 : ℝ))).sub_const u
  have hzero : 2 * ⟪w - u, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫ = 0 := by
    simpa [matApplyCLM_apply] using hmin0.hasDerivAt_eq_zero hderiv.norm_sq
  have hskew : ⟪w - u, Matrix.toEuclideanCLM (𝕜 := ℝ) A (w - u)⟫ = 0 := by
    rw [real_inner_comm]; exact inner_toEuclideanCLM_self_eq_zero_of_skew hAskew (w - u)
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A w = Matrix.toEuclideanCLM (𝕜 := ℝ) A (w - u) +
    Matrix.toEuclideanCLM (𝕜 := ℝ) A u by rw [map_sub, sub_add_cancel], inner_add_right, hskew,
    zero_add] at hzero
  linarith

private theorem exists_slice_lower_bound {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ))) (u : EuclideanSpace ℝ n)
    (q : Submodule ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ))
    (hdisj : Disjoint
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ))
        ((isotropy G u).map Unitary.toUnits)).toSubmodule q) :
    let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)
    let LG := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ))
      (G.map Unitary.toUnits)).toSubmodule
    ∃ c₀ > 0, ∀ X ∈ q, X ∈ LG → c₀ * ‖e X‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (e X) u‖ := by
  let _ : T2Space (Matrix n n ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix n n ℝ) ∞
  let G' : Subgroup (Matrix n n ℝ)ˣ := G.map Unitary.toUnits
  let H' : Subgroup (Matrix n n ℝ)ˣ := (isotropy G u).map Unitary.toUnits
  have hG' : IsClosed (G' : Set (Matrix n n ℝ)ˣ) := isClosed_map_toUnits hG
  have hH' : IsClosed (H' : Set (Matrix n n ℝ)ˣ) := isClosed_map_toUnits (isClosed_isotropy hG u)
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)
  let LG := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) G').toSubmodule
  let LH := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) H').toSubmodule
  let Msub : Submodule ℝ (Matrix n n ℝ) := (q ⊓ LG).map e.toLinearEquiv.toLinearMap
  have hker : LinearMap.ker ((matApplyCLM u).toLinearMap.domRestrict Msub) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨A, hAM⟩ hAu
    ext1
    rcases Submodule.mem_map.mp hAM with ⟨X, ⟨hXq, hXLG⟩, rfl⟩
    have hAu' : Matrix.toEuclideanCLM (𝕜 := ℝ) (e X) u = 0 := hAu
    have hexpG : ∀ t : ℝ, TauCeti.expUnit (t • e X) ∈ G' := by
      have hX' : e.symm (e X) ∈ TauCeti.Lie.lieSubalgebraOfSubgroup
          (I := 𝓘(ℝ, Matrix n n ℝ)) G' := by
        rw [LieEquiv.symm_apply_apply]; exact hXLG
      exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hG' (e X)).mp hX'
    have hconst : ∀ t : ℝ, matApplyCLM u (NormedSpace.exp (t • e X)) = u := by
      let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ matApplyCLM u (NormedSpace.exp (t • e X))
      have hd : ∀ s : ℝ, HasDerivAt γ 0 s := fun s ↦ by
        have hc := (matApplyCLM u).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_exp_smul_const (e X) s)
        have h0 : matApplyCLM u (NormedSpace.exp (s • e X) * e X) = 0 := by
          rw [matApplyCLM_apply, map_mul]
          change Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • e X))
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (e X) u) = 0
          rw [hAu', map_zero]
        rwa [h0] at hc
      intro t
      simpa [γ, matApplyCLM_apply] using is_const_of_deriv_eq_zero
        (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    have hexpH : ∀ t : ℝ, TauCeti.expUnit (t • e X) ∈ H' := fun t ↦ by
      obtain ⟨gt, hgtG, hgt_eq⟩ := hexpG t
      have hcoe : (gt : Matrix n n ℝ) = NormedSpace.exp (t • e X) := by
        simpa [TauCeti.expUnit_coe] using congrArg Units.val hgt_eq
      exact ⟨gt, ⟨hgtG, by rw [act_eq_toEuclideanCLM, hcoe]; exact hconst t⟩, hgt_eq⟩
    have hXLH : X ∈ LH := by
      have h1 := (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hH' (e X)).mpr hexpH
      rwa [LieEquiv.symm_apply_apply] at h1
    simp [Submodule.disjoint_def.mp hdisj X hXLH hXq]
  obtain ⟨K_anti, hK_pos, hanti⟩ := LinearMap.exists_antilipschitzWith _ hker
  refine ⟨(K_anti : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hK_pos), fun X hXq hXLG ↦ ?_⟩
  have h1 := hanti.le_mul_dist (⟨e X, Submodule.mem_map.mpr ⟨X, ⟨hXq, hXLG⟩, rfl⟩⟩ : Msub) 0
  simp only [dist_zero_right, map_zero, LinearMap.domRestrict_apply,
    ContinuousLinearMap.coe_coe, matApplyCLM_apply] at h1
  exact (inv_mul_le_iff₀ (by exact_mod_cast hK_pos)).mpr h1

private theorem exists_local_slice_aux {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ))) (u : EuclideanSpace ℝ n) :
    ∃ δ > 0, ∀ v ∈ Metric.ball u δ, ∃ g₀ ∈ G, isotropy G (act g₀ v) ≤ isotropy G u := by
  let _ : CompactSpace (Matrix.orthogonalGroup n ℝ) := compactSpace_orthogonal
  let _ : IsTopologicalGroup (Matrix.orthogonalGroup n ℝ) := isTopologicalGroup_orthogonal
  let _ : FirstCountableTopology (Matrix.orthogonalGroup n ℝ) := firstCountableTopology_orthogonal
  let _ : T2Space (Matrix n n ℝ)ˣ :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix n n ℝ) ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ) :=
    (unitsLieAlgebraEquiv (R := Matrix n n ℝ)).symm.finiteDimensional
  let H : Subgroup (Matrix.orthogonalGroup n ℝ) := isotropy G u
  let G' : Subgroup (Matrix n n ℝ)ˣ := G.map Unitary.toUnits
  let H' : Subgroup (Matrix n n ℝ)ˣ := H.map Unitary.toUnits
  have hG' : IsClosed (G' : Set (Matrix n n ℝ)ˣ) := isClosed_map_toUnits hG
  have hH' : IsClosed (H' : Set (Matrix n n ℝ)ˣ) := isClosed_map_toUnits (isClosed_isotropy hG u)
  let LG := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) G').toSubmodule
  let LH := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) H').toSubmodule
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)
  by_contra hno
  push Not at hno
  choose v hv_ball hv_bad using fun k : ℕ ↦ hno (1 / (k + 1 : ℝ)) (by positivity)
  choose g₀ hg₀G hg₀_dist hg₀_orth using fun k : ℕ ↦ exists_min_orth_slice hG u (v k)
  let w : ℕ → EuclideanSpace ℝ n := fun k ↦ act (g₀ k) (v k)
  have hw_tendsto : Tendsto w atTop (𝓝 u) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖v k - u‖ < 1 / (k + 1 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hv_ball k
    have h2 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith [hg₀_dist k]
  have hex_bad : ∀ k : ℕ, ∃ g ∈ G, act g (w k) = w k ∧ g ∉ H := fun k ↦ by
    obtain ⟨g, hg1, hg2⟩ := IsConcreteLE.not_le_iff_exists.mp (hv_bad k (g₀ k) (hg₀G k))
    exact ⟨g, (mem_isotropy_iff.mp hg1).1, (mem_isotropy_iff.mp hg1).2, hg2⟩
  choose gk hgkG hgk_fix hgk_notH using hex_bad
  obtain ⟨g_inf, hg_infG, φ, hφmono, hgk_tendsto⟩ := hG.isCompact.tendsto_subseq hgkG
  have hwφ_tendsto : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 u) :=
    hw_tendsto.comp hφmono.tendsto_atTop
  have hg_infH : g_inf ∈ H := ⟨hg_infG, tendsto_nhds_unique
    ((continuous_act.tendsto (g_inf, u)).comp (hgk_tendsto.prodMk_nhds hwφ_tendsto))
    (hwφ_tendsto.congr fun k ↦ (hgk_fix (φ k)).symm)⟩
  let s : ℕ → Matrix.orthogonalGroup n ℝ := fun k ↦ g_inf⁻¹ * gk (φ k)
  have hs_tendsto : Tendsto s atTop (𝓝 1) := by
    simpa [s] using (tendsto_const_nhds (x := g_inf⁻¹)).mul hgk_tendsto
  have hs_memG : ∀ k, s k ∈ G := fun k ↦ G.mul_mem (G.inv_mem hg_infG) (hgkG (φ k))
  have hs_notH : ∀ k, s k ∉ H := fun k hsH ↦
    hgk_notH (φ k) (by simpa [s] using H.mul_mem hg_infH hsH)
  obtain ⟨q, _, hcomplH, _, _, hfH⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := 𝓘(ℝ, Matrix n n ℝ)) hH'
  obtain ⟨qG, εG, _, hεG, hsepG, hfG⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := 𝓘(ℝ, Matrix n n ℝ)) hG'
  have hsU_tendsto : Tendsto (fun k ↦ Unitary.toUnits (s k)) atTop (𝓝 (1 : (Matrix n n ℝ)ˣ)) := by
    have hc := ((Unitary.continuous_toUnits (M := Matrix n n ℝ)).tendsto 1).comp hs_tendsto
    rwa [map_one] at hc
  let z : ℕ → LH × q := fun k ↦ hfH.localInverse (Unitary.toUnits (s k))
  have hsrcH1 : (1 : (Matrix n n ℝ)ˣ) ∈ hfH.localInverse.source := by
    simpa only [Submodule.lieExpMulLieExp_zero] using hfH.localInverse_mem_source
  have hz_tendsto : Tendsto z atTop (𝓝 0) := by
    have hinv1 : hfH.localInverse (1 : (Matrix n n ℝ)ˣ) = 0 := by
      simpa only [Submodule.lieExpMulLieExp_zero] using
        hfH.localInverse_left_inv (x' := (0 : LH × q)) hfH.localInverse_mem_target
    have hc : ContinuousAt hfH.localInverse (1 : (Matrix n n ℝ)ˣ) := by
      simpa only [Submodule.lieExpMulLieExp_zero] using hfH.contMDiffAt_localInverse.continuousAt
    have hcomp := hc.tendsto.comp hsU_tendsto
    rwa [hinv1] at hcomp
  let Xseq : ℕ → LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ := fun k ↦ (z k).2
  have hX_tendsto : Tendsto Xseq atTop (𝓝 0) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto (0 : LH × q)).comp hz_tendsto
  have hprod_ev : ∀ᶠ k in atTop,
      lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) ((z k).1 : LeftInvariantDerivation _ _) *
        lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (Xseq k) = Unitary.toUnits (s k) := by
    filter_upwards [hsU_tendsto.eventually (hfH.localInverse_open_source.mem_nhds hsrcH1)] with k hk
    simpa only [z, Xseq, Function.comp_apply, Submodule.lieExpMulLieExp_apply] using
      hfH.localInverse_right_inv hk
  have hexpX_G_ev : ∀ᶠ k in atTop, lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (Xseq k) ∈ G' := by
    filter_upwards [hprod_ev] with k hk
    have hY_G := Subgroup.map_mono (isotropy_le G u)
      (TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH' (z k).1.2)
    simpa [← hk] using G'.mul_mem (G'.inv_mem hY_G) ⟨s k, hs_memG k, rfl⟩
  have hX_ne_ev : ∀ᶠ k in atTop, Xseq k ≠ 0 := by
    filter_upwards [hprod_ev] with k hk hzero
    rw [hzero, lieExp_zero, mul_one] at hk
    have hY_H := TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH' (z k).1.2
    rw [hk] at hY_H
    obtain ⟨h, hhH, hh_eq⟩ := hY_H
    exact hs_notH k (toUnits_injective hh_eq ▸ hhH)
  have hexpX_tendsto : Tendsto (fun k ↦ lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (Xseq k)) atTop
      (𝓝 (1 : (Matrix n n ℝ)ˣ)) := by
    have hcomp := ((contMDiff_lieExp (I := 𝓘(ℝ, Matrix n n ℝ))
      (G := (Matrix n n ℝ)ˣ)).continuous.tendsto 0).comp hX_tendsto
    rwa [lieExp_zero] at hcomp
  let zG : ℕ → LG × qG := fun k ↦ hfG.localInverse (lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (Xseq k))
  have hsrcG1 : (1 : (Matrix n n ℝ)ˣ) ∈ hfG.localInverse.source := by
    simpa only [Submodule.lieExpMulLieExp_zero] using hfG.localInverse_mem_source
  have hzG_tendsto : Tendsto zG atTop (𝓝 0) := by
    have hinv1 : hfG.localInverse (1 : (Matrix n n ℝ)ˣ) = 0 := by
      simpa only [Submodule.lieExpMulLieExp_zero] using
        hfG.localInverse_left_inv (x' := (0 : LG × qG)) hfG.localInverse_mem_target
    have hc : ContinuousAt hfG.localInverse (1 : (Matrix n n ℝ)ˣ) := by
      simpa only [Submodule.lieExpMulLieExp_zero] using hfG.contMDiffAt_localInverse.continuousAt
    have hcomp := hc.tendsto.comp hexpX_tendsto
    rwa [hinv1] at hcomp
  have hX_LG_ev : ∀ᶠ k in atTop, Xseq k ∈ LG := by
    let WG : ℕ → LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ := fun k ↦ (zG k).1
    let ZG : ℕ → LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (Matrix n n ℝ)ˣ := fun k ↦ (zG k).2
    have hWG_t : Tendsto WG atTop (𝓝 0) :=
      ((continuous_subtype_val.comp continuous_fst).tendsto (0 : LG × qG)).comp hzG_tendsto
    have hZG_t : Tendsto ZG atTop (𝓝 0) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto (0 : LG × qG)).comp hzG_tendsto
    have hexpWG_eq : (fun k ↦ lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (WG k)) =ᶠ[atTop]
        fun k ↦ lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (Xseq k) := by
      filter_upwards [hexpX_tendsto.eventually (hfG.localInverse_open_source.mem_nhds hsrcG1),
        hexpX_G_ev, hZG_t.eventually (Metric.ball_mem_nhds 0 hεG)] with k hk_src hk_G hk_ball
      have hprodG : lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (WG k) *
          lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (ZG k) =
          lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (Xseq k) := by
        simpa only [zG, WG, ZG, Function.comp_apply, Submodule.lieExpMulLieExp_apply] using
          hfG.localInverse_right_inv hk_src
      have hZ_G : lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (ZG k) ∈ G' := by
        have hW_G : lieExp (I := 𝓘(ℝ, Matrix n n ℝ)) (WG k) ∈ G' :=
          TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hG' (zG k).1.2
        simpa [← hprodG] using G'.mul_mem (G'.inv_mem hW_G) hk_G
      have hZ0 : ZG k = 0 :=
        (hsepG _ (zG k).2.2 (by simpa [Metric.mem_ball, dist_zero_right] using hk_ball)).mp hZ_G
      simpa [hZ0, lieExp_zero, mul_one] using hprodG
    filter_upwards [TauCeti.eventuallyEq_of_tendsto_of_lieExp_eventuallyEq hWG_t hX_tendsto
      hexpWG_eq] with k hk
    rw [← hk]; exact (zG k).1.2
  obtain ⟨c₀, hc₀_pos, hlower_lin⟩ := exists_slice_lower_bound hG u q hcomplH.disjoint
  let Aseq : ℕ → Matrix n n ℝ := fun k ↦ e (Xseq k)
  have hA_tendsto : Tendsto Aseq atTop (𝓝 0) := by
    have hcont : Continuous (e.toLinearEquiv : _ → Matrix n n ℝ) :=
      LinearMap.continuous_of_finiteDimensional e.toLinearEquiv.toLinearMap
    have hcomp := (hcont.tendsto 0).comp hX_tendsto
    rwa [map_zero] at hcomp
  obtain ⟨Crem, hCrem_ev⟩ := (exp_neg_sub_one_bigO (n := n)).bound
  let C_rem : ℝ := max Crem 1
  let Cu : ℝ := ‖matApplyCLM u‖
  have hA_small_ev : ∀ᶠ k in atTop,
      ‖NormedSpace.exp (-Aseq k) - 1 - (-Aseq k)‖ ≤ C_rem * ‖Aseq k‖ ^ 2 ∧
      Cu * C_rem * ‖Aseq k‖ ≤ c₀ / 2 := by
    have h2 : Tendsto (fun k ↦ Cu * C_rem * ‖Aseq k‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hA_tendsto.norm
    filter_upwards [hA_tendsto.eventually hCrem_ev,
      h2.eventually (gt_mem_nhds (half_pos hc₀_pos))] with k hk1 hk2
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hk1
    exact ⟨hk1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), hk2.le⟩
  have hcontra_ev : ∀ᶠ k in atTop, (c₀ / 2) ^ 2 ≤ 2 * Cu * C_rem * ‖w (φ k) - u‖ := by
    filter_upwards [hprod_ev, hexpX_G_ev, hX_ne_ev, hX_LG_ev, hA_small_ev] with
      k hk_prod hk_expG hk_Xne hk_XLG hk_small
    obtain ⟨hk_H, hhk_H_mem, hhk_H_eq⟩ :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH' (z k).1.2
    obtain ⟨rk, _, hrk_eq⟩ := hk_expG
    let pk : Matrix.orthogonalGroup n ℝ := g_inf * hk_H
    have hpk_H : pk ∈ H := H.mul_mem hg_infH hhk_H_mem
    have hgk_eq : gk (φ k) = pk * rk := toUnits_injective <| by
      calc Unitary.toUnits (gk (φ k)) = Unitary.toUnits g_inf * Unitary.toUnits (s k) := by
            simp [s, map_mul]
        _ = Unitary.toUnits g_inf * (Unitary.toUnits hk_H * Unitary.toUnits rk) := by
            rw [← hk_prod, hhk_H_eq, hrk_eq]
        _ = Unitary.toUnits (pk * rk) := by simp [pk, map_mul, mul_assoc]
    have hnorm_eq : ‖w (φ k) - act rk⁻¹ u‖ = ‖w (φ k) - u‖ := by
      have hrk_w : act rk (w (φ k)) = act pk⁻¹ (w (φ k)) := by
        have h1 : act (pk * rk) (w (φ k)) = w (φ k) := by rw [← hgk_eq, hgk_fix]
        rw [act_mul] at h1; simpa [act_inv_act] using congrArg (act pk⁻¹) h1
      calc ‖w (φ k) - act rk⁻¹ u‖ = ‖act rk (w (φ k) - act rk⁻¹ u)‖ := (norm_act rk _).symm
        _ = ‖act rk (w (φ k)) - u‖ := by rw [act_sub, act_act_inv]
        _ = ‖act pk⁻¹ (w (φ k)) - act pk⁻¹ u‖ := by
            rw [hrk_w, (mem_isotropy_iff.mp (H.inv_mem hpk_H)).2]
        _ = ‖act pk⁻¹ (w (φ k) - u)‖ := by rw [act_sub]
        _ = ‖w (φ k) - u‖ := norm_act pk⁻¹ _
    have hsq_eq : ‖u - act rk⁻¹ u‖ ^ 2 = -(2 * ⟪w (φ k) - u, u - act rk⁻¹ u⟫) := by
      have hexp := norm_add_sq_real (w (φ k) - u) (u - act rk⁻¹ u)
      rw [sub_add_sub_cancel, hnorm_eq] at hexp; linarith
    have hrk_inv_coe : ((rk⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        NormedSpace.exp (-Aseq k) := by
      have h1 : Unitary.toUnits rk⁻¹ = TauCeti.expUnit (-Aseq k) := by
        rw [map_inv, hrk_eq, ← lieExp_neg, lieExp_eq_expUnit, map_neg]
        simp only [Aseq, e, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
      have hval := congrArg Units.val h1
      rwa [Unitary.val_toUnits_apply, TauCeti.expUnit_coe] at hval
    let Rk : Matrix n n ℝ := NormedSpace.exp (-Aseq k) - 1 - (-Aseq k)
    have hdiff_eq : u - act rk⁻¹ u = matApplyCLM u (Aseq k) - matApplyCLM u Rk := by
      rw [act_eq_toEuclideanCLM, hrk_inv_coe]
      calc u - Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-Aseq k)) u
            = matApplyCLM u 1 - matApplyCLM u (NormedSpace.exp (-Aseq k)) := by
              simp [matApplyCLM_apply]
        _ = matApplyCLM u (1 - NormedSpace.exp (-Aseq k)) := (map_sub _ _ _).symm
        _ = matApplyCLM u (Aseq k - Rk) := by congr 1; simp only [Rk]; abel
        _ = matApplyCLM u (Aseq k) - matApplyCLM u Rk := map_sub _ _ _
    have hmatRk_norm : ‖matApplyCLM u Rk‖ ≤ Cu * C_rem * ‖Aseq k‖ ^ 2 := by
      calc ‖matApplyCLM u Rk‖ ≤ Cu * ‖Rk‖ := (matApplyCLM u).le_opNorm Rk
        _ ≤ Cu * (C_rem * ‖Aseq k‖ ^ 2) := mul_le_mul_of_nonneg_left hk_small.1 (norm_nonneg _)
        _ = Cu * C_rem * ‖Aseq k‖ ^ 2 := (mul_assoc _ _ _).symm
    have horth_k : ⟪w (φ k) - u, matApplyCLM u (Aseq k)⟫ = 0 := hg₀_orth (φ k) (Xseq k) hk_XLG
    have hupper : ‖u - act rk⁻¹ u‖ ^ 2 ≤ 2 * Cu * C_rem * ‖w (φ k) - u‖ * ‖Aseq k‖ ^ 2 := by
      rw [hsq_eq, hdiff_eq, inner_sub_right, horth_k, zero_sub, mul_neg, neg_neg]
      have hcs := real_inner_le_norm (w (φ k) - u) (matApplyCLM u Rk)
      have h2 := mul_le_mul_of_nonneg_left hmatRk_norm (norm_nonneg (w (φ k) - u))
      nlinarith
    have hlower_sq : (c₀ / 2) ^ 2 * ‖Aseq k‖ ^ 2 ≤ ‖u - act rk⁻¹ u‖ ^ 2 := by
      have htri : ‖matApplyCLM u (Aseq k)‖ - ‖matApplyCLM u Rk‖ ≤ ‖u - act rk⁻¹ u‖ :=
        hdiff_eq ▸ norm_sub_norm_le _ _
      have hlin : c₀ * ‖Aseq k‖ ≤ ‖matApplyCLM u (Aseq k)‖ :=
        hlower_lin (Xseq k) (z k).2.2 hk_XLG
      have hquad : Cu * C_rem * ‖Aseq k‖ ^ 2 ≤ (c₀ / 2) * ‖Aseq k‖ := by
        have := mul_le_mul_of_nonneg_right hk_small.2 (norm_nonneg (Aseq k)); linarith
      have hlower_vec : (c₀ / 2) * ‖Aseq k‖ ≤ ‖u - act rk⁻¹ u‖ := by linarith
      nlinarith [mul_nonneg (half_pos hc₀_pos).le (norm_nonneg (Aseq k))]
    exact le_of_mul_le_mul_right (hlower_sq.trans hupper)
      (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hk_Xne (e.injective (by simpa [Aseq] using h0))))
  have hrhs_tendsto : Tendsto (fun k ↦ 2 * Cu * C_rem * ‖w (φ k) - u‖) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k ↦ ‖w (φ k) - u‖) atTop (𝓝 0) := by
      simpa using (hwφ_tendsto.sub (tendsto_const_nhds (x := u))).norm
    simpa using tendsto_const_nhds.mul hnorm0
  exact absurd (ge_of_tendsto hrhs_tendsto hcontra_ev)
    (not_le_of_gt (sq_pos_of_pos (half_pos hc₀_pos)))

end MatrixLieHelpers

section DescendingChain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Descending chain condition for closed orthogonal subgroups**: every antitone sequence of
closed subgroups of `Matrix.orthogonalGroup n ℝ` stabilizes at a finite index. -/
theorem exists_stabilizes_of_antitone_isClosed
    (H : ℕ → Subgroup (Matrix.orthogonalGroup n ℝ)) (hanti : Antitone H)
    (hclosed : ∀ k, IsClosed (H k : Set (Matrix.orthogonalGroup n ℝ))) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, H k = H k₀ :=
  exists_stabilizes_of_antitone_isClosed_aux H hanti hclosed

end DescendingChain

section FiniteOrbitTypes

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exists_minimal_closed_subgroup
    (P : Subgroup (Matrix.orthogonalGroup n ℝ) → Prop)
    {G₀ : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hG₀_closed : IsClosed (G₀ : Set (Matrix.orthogonalGroup n ℝ))) (hG₀ : P G₀) :
    ∃ G ≤ G₀, IsClosed (G : Set (Matrix.orthogonalGroup n ℝ)) ∧ P G ∧
      ∀ H < G, IsClosed (H : Set (Matrix.orthogonalGroup n ℝ)) → ¬ P H := by
  by_contra hno
  push Not at hno
  have hstep : ∀ G : {K : Subgroup (Matrix.orthogonalGroup n ℝ) //
      K ≤ G₀ ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ)) ∧ P K},
      ∃ H : {K : Subgroup (Matrix.orthogonalGroup n ℝ) //
        K ≤ G₀ ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ)) ∧ P K}, H.1 < G.1 := by
    rintro ⟨G, hle, hcl, hP⟩
    obtain ⟨H, hlt, hHcl, hHP⟩ := hno G hle hcl hP
    exact ⟨⟨H, hlt.le.trans hle, hHcl, hHP⟩, hlt⟩
  let seq : ℕ → {K : Subgroup (Matrix.orthogonalGroup n ℝ) //
      K ≤ G₀ ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ)) ∧ P K} :=
    Nat.rec ⟨G₀, le_rfl, hG₀_closed, hG₀⟩ fun _ G ↦ (hstep G).choose
  have hstrict : ∀ k, (seq (k + 1)).1 < (seq k).1 := fun k ↦ (hstep (seq k)).choose_spec
  obtain ⟨k₀, hk₀⟩ := exists_stabilizes_of_antitone_isClosed (fun k ↦ (seq k).1)
    (antitone_nat_of_succ_le fun k ↦ (hstrict k).le) fun k ↦ (seq k).2.2.1
  exact (hstrict k₀).ne (hk₀ (k₀ + 1) (Nat.le_succ k₀))

/-- **Mostow–Montgomery–Yang finiteness of orthogonal orbit types**: for any closed subgroup
`G ≤ Matrix.orthogonalGroup n ℝ`, finitely many closed subgroups of `G` represent all
`G`-conjugacy classes of isotropy subgroups `isotropy G x` for `x : EuclideanSpace ℝ n`. -/
theorem exists_finite_isotropy_representatives
    (G : Subgroup (Matrix.orthogonalGroup n ℝ))
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ))) :
    ∃ S : Finset (Subgroup (Matrix.orthogonalGroup n ℝ)),
      (∀ K ∈ S, K ≤ G ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ))) ∧
      ∀ x : EuclideanSpace ℝ n, ∃ K ∈ S, IsConjugateIn G (isotropy G x) K := by
  classical
  let HasFinRep (H : Subgroup (Matrix.orthogonalGroup n ℝ)) : Prop :=
    ∃ S : Finset (Subgroup (Matrix.orthogonalGroup n ℝ)),
      (∀ K ∈ S, K ≤ H ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ))) ∧
      ∀ x : EuclideanSpace ℝ n, ∃ K ∈ S, IsConjugateIn H (isotropy H x) K
  by_contra hnot
  obtain ⟨G₁, _, hG₁_closed, hG₁_not, hG₁_min⟩ :=
    exists_minimal_closed_subgroup (fun H ↦ ¬ HasFinRep H) hG hnot
  let F : Submodule ℝ (EuclideanSpace ℝ n) :=
    { carrier := {x | ∀ g ∈ G₁, act g x = x}
      add_mem' := fun hx hy g hg ↦ by rw [act_add, hx g hg, hy g hg]
      zero_mem' := fun g _ ↦ act_zero g
      smul_mem' := fun r _ hx g hg ↦ by rw [act_smul, hx g hg] }
  let SF : Set (EuclideanSpace ℝ n) := Metric.sphere (0 : EuclideanSpace ℝ n) 1 ∩ (Fᗮ : Set _)
  have hSF_compact : IsCompact SF :=
    (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).inter_right Fᗮ.isClosed_of_finiteDimensional
  have hu_prop : ∀ u ∈ SF,
      ∃ (δ : ℝ) (Su : Finset (Subgroup (Matrix.orthogonalGroup n ℝ))), 0 < δ ∧
        (∀ K ∈ Su, K ≤ G₁ ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ))) ∧
        ∀ v ∈ Metric.ball u δ, ∃ K ∈ Su, IsConjugateIn G₁ (isotropy G₁ v) K := fun u hu ↦ by
    have hu_notF : u ∉ F := fun huF ↦ by
      have hu0 : u = 0 := inner_self_eq_zero.mp (hu.2 u huF)
      have h1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.1
      simp [hu0] at h1
    have hHu_lt : isotropy G₁ u < G₁ := lt_of_le_of_ne (isotropy_le G₁ u) fun heq ↦
      hu_notF fun g hg ↦ (mem_isotropy_iff.mp (heq ▸ hg)).2
    obtain ⟨Su, hSu_sub, hSu_rep⟩ :=
      not_not.mp (hG₁_min _ hHu_lt (isClosed_isotropy hG₁_closed u))
    obtain ⟨δ, hδ, hslice⟩ := exists_local_slice_aux hG₁_closed u
    refine ⟨δ, Su, hδ, fun K hK ↦ ⟨(hSu_sub K hK).1.trans (isotropy_le G₁ u), (hSu_sub K hK).2⟩,
      fun v hv ↦ ?_⟩
    obtain ⟨g₀, hg₀G, hle⟩ := hslice v hv
    have heq_iso : isotropy G₁ (act g₀ v) = isotropy (isotropy G₁ u) (act g₀ v) := by
      ext g
      exact ⟨fun hg ↦ ⟨hle hg, (mem_isotropy_iff.mp hg).2⟩,
        fun hg ↦ ⟨isotropy_le G₁ u (mem_isotropy_iff.mp hg).1, (mem_isotropy_iff.mp hg).2⟩⟩
    obtain ⟨K, hKSu, hconj⟩ := hSu_rep (act g₀ v)
    exact ⟨K, hKSu, (isConjugateIn_isotropy_act hg₀G v).trans
      (heq_iso ▸ hconj.mono (isotropy_le G₁ u))⟩
  let δfn : SF → ℝ := fun u ↦ (hu_prop u.1 u.2).choose
  let Sfn : SF → Finset (Subgroup (Matrix.orthogonalGroup n ℝ)) :=
    fun u ↦ (hu_prop u.1 u.2).choose_spec.choose
  obtain ⟨t, ht⟩ := hSF_compact.elim_finite_subcover (fun u : SF ↦ Metric.ball u.1 (δfn u))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hu_prop x hx).choose_spec.choose_spec.1⟩
  refine hG₁_not ⟨insert G₁ (t.biUnion Sfn), fun K hK ↦ ?_, fun x ↦ ?_⟩
  · rcases Finset.mem_insert.mp hK with rfl | hK'
    · exact ⟨le_rfl, hG₁_closed⟩
    · rcases Finset.mem_biUnion.mp hK' with ⟨u, _, hKu⟩
      exact (hu_prop u.1 u.2).choose_spec.choose_spec.2.1 K hKu
  · let x₀ : EuclideanSpace ℝ n := (F.orthogonalProjectionOnto x : EuclideanSpace ℝ n)
    let x₁ : EuclideanSpace ℝ n := x - x₀
    have hiso_x₁ : isotropy G₁ x = isotropy G₁ x₁ := by
      ext g; simp only [mem_isotropy_iff]
      refine and_congr_right fun hg ↦ ?_
      rw [show x = x₀ + x₁ from (add_sub_cancel x₀ x).symm, act_add,
        (F.orthogonalProjectionOnto x).2 g hg]
      exact add_right_inj x₀
    by_cases hx₁0 : x₁ = 0
    · exact ⟨G₁, Finset.mem_insert_self _ _, by
        rw [hiso_x₁, hx₁0, isotropy_zero]; exact IsConjugateIn.refl⟩
    · let v : EuclideanSpace ℝ n := ‖x₁‖⁻¹ • x₁
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₁0)]
      have hvSF : v ∈ SF := ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hv_norm,
        Fᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal x)⟩
      rcases Set.mem_iUnion₂.mp (ht hvSF) with ⟨u, hut, hvu⟩
      obtain ⟨K, hKu, hconj⟩ := (hu_prop u.1 u.2).choose_spec.choose_spec.2.2 v hvu
      exact ⟨K, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hut, hKu⟩), by
        rwa [hiso_x₁, ← isotropy_smul (inv_ne_zero (norm_ne_zero_iff.mpr hx₁0)) x₁]⟩

end FiniteOrbitTypes

section OrbitConcentrationSplitting

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Self-conjugacy rigidity for closed orthogonal subgroups**: if `H` is closed in
`Matrix.orthogonalGroup n ℝ` and `g H g⁻¹ ≤ H`, then `g H g⁻¹ = H`. -/
theorem map_conj_eq_of_le_of_isClosed
    {H : Subgroup (Matrix.orthogonalGroup n ℝ)}
    (hH : IsClosed (H : Set (Matrix.orthogonalGroup n ℝ)))
    {g : Matrix.orthogonalGroup n ℝ}
    (hle : H.map (MulAut.conj g).toMonoidHom ≤ H) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  let _ : FirstCountableTopology (Matrix.orthogonalGroup n ℝ) := firstCountableTopology_orthogonal
  refine le_antisymm hle fun h hh ↦ ?_
  have hpow : ∀ m : ℕ, g ^ m * h * (g ^ m)⁻¹ ∈ H := fun m ↦ by
    induction m with
    | zero => simpa using hh
    | succ m ih => simpa [pow_succ', mul_assoc] using hle ⟨_, ih, rfl⟩
  obtain ⟨a, _, φ, hφmono, hφ⟩ :=
    (isCompact_univ (X := Matrix.orthogonalGroup n ℝ)).tendsto_subseq
      (fun k : ℕ ↦ Set.mem_univ (g ^ k))
  let d : ℕ → ℕ := fun k ↦ φ (k + 1) - φ k
  have hd_pos : ∀ k, 1 ≤ d k := fun k ↦ Nat.sub_pos_of_lt (hφmono (Nat.lt_succ_self k))
  have hg_d : Tendsto (fun k ↦ g ^ (d k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ g ^ φ (k + 1) * (g ^ φ k)⁻¹) atTop (𝓝 (a * a⁻¹)) :=
      (hφ.comp (tendsto_add_atTop_nat 1)).mul hφ.inv
    rw [mul_inv_cancel] at h1
    refine h1.congr fun k ↦ (eq_mul_inv_of_mul_eq ?_).symm
    rw [← pow_add, Nat.sub_add_cancel (hφmono (Nat.lt_succ_self k)).le]
  have hg_dm1 : Tendsto (fun k ↦ g ^ (d k - 1)) atTop (𝓝 g⁻¹) := by
    have h1 : Tendsto (fun k ↦ g⁻¹ * g ^ (d k)) atTop (𝓝 g⁻¹) := by
      simpa using (tendsto_const_nhds (x := g⁻¹)).mul hg_d
    refine h1.congr fun k ↦ ?_
    conv_lhs => rw [(Nat.sub_add_cancel (hd_pos k)).symm, pow_succ', ← mul_assoc,
      inv_mul_cancel, one_mul]
  have hconj_lim : Tendsto (fun k ↦ g ^ (d k - 1) * h * (g ^ (d k - 1))⁻¹) atTop
      (𝓝 (g⁻¹ * h * g)) := by
    simpa [inv_inv] using (hg_dm1.mul tendsto_const_nhds).mul hg_dm1.inv
  exact ⟨g⁻¹ * h * g, hH.mem_of_tendsto hconj_lim
    (Filter.Eventually.of_forall fun k ↦ hpow (d k - 1)), by simp [MulAut.conj_apply]; group⟩

private theorem infDist_act_orbit {G : Subgroup (Matrix.orthogonalGroup n ℝ)}
    {h : Matrix.orthogonalGroup n ℝ} (hh : h ∈ G) (x z : EuclideanSpace ℝ n) :
    Metric.infDist (act h x) (orbit G z) = Metric.infDist x (orbit G z) := by
  have himg : (Matrix.UnitaryGroup.toLinearIsometryEquiv h) '' orbit G z = orbit G z := by
    ext y
    constructor
    · rintro ⟨w, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨h * g, G.mul_mem hh hg, by rw [act_mul]; rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨act (h⁻¹ * g) z, ⟨h⁻¹ * g, G.mul_mem (G.inv_mem hh) hg, rfl⟩, by
        change act h (act (h⁻¹ * g) z) = act g z; rw [← act_mul, mul_inv_cancel_left]⟩
  have h1 := Metric.infDist_image (Matrix.UnitaryGroup.toLinearIsometryEquiv h).isometry
    (x := x) (t := orbit G z)
  rw [himg] at h1
  exact h1

private theorem exists_maximal_of_strictOrder {α : Type*} (r : α → α → Prop)
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    {s : Finset α} (hs : s.Nonempty) : ∃ m ∈ s, ∀ y ∈ s, ¬ r m y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨m, hms, hmax⟩ := ih hse
      by_cases hma : r m a
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy hay ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hirr y hay
        · exact hmax y hys (htrans m a y hma hay)
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun y hy hmy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hma hmy
        · exact hmax y hys hmy
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      exact ⟨a, Finset.mem_singleton_self a, fun y hy hay ↦
        hirr a (Finset.mem_singleton.mp hy ▸ hay)⟩

private theorem exists_subseq_of_not_tendsto_atTop {f : ℕ → ℝ}
    (hf : ¬ Tendsto f atTop atTop) :
    ∃ (M : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ j, f (ψ j) < M := by
  rw [tendsto_atTop_atTop] at hf; push Not at hf
  rcases hf with ⟨M, hM⟩
  let ψ : ℕ → ℕ := Nat.rec (hM 0).choose fun _ prev ↦ (hM (prev + 1)).choose
  exact ⟨M, ψ, strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hM (ψ j + 1)).choose_spec.1,
    fun j ↦ by cases j with
      | zero => exact (hM 0).choose_spec.2
      | succ j => exact (hM (ψ j + 1)).choose_spec.2⟩

private theorem exists_strictMono_eq_of_finset {α : Type*} (S : Finset α) (f : ℕ → α)
    (hf : ∀ k, f k ∈ S) : ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) = a := by
  let _ : Finite S := Finset.finite_toSet S
  obtain ⟨⟨a, haS⟩, hinf⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨f k, hf k⟩ : S))
  have hA_inf : (Set.ofPred fun k : ℕ ↦ f k = a).Infinite :=
    (Set.infinite_coe_iff.mp hinf).mono fun _ hk ↦ congrArg Subtype.val hk
  exact ⟨a, haS, Nat.nth (fun k ↦ f k = a), Nat.nth_strictMono hA_inf,
    fun k ↦ Nat.nth_mem_of_infinite hA_inf k⟩

/-- **Bartsch / Cingolani–Clapp–Secchi orbit-concentration splitting**: for any closed subgroup
`G ≤ Matrix.orthogonalGroup n ℝ` and sequence `y : ℕ → EuclideanSpace ℝ n`, there exist a strictly
increasing subsequence `φ`, a closed subgroup `K ≤ G`, and a sequence `ζ` at bounded distance from
`orbit G (y (φ k))` with constant isotropy `isotropy G (ζ k) = K` and diverging distinct-coset
`G`-translates. -/
theorem exists_subseq_orbit_splitting
    (G : Subgroup (Matrix.orthogonalGroup n ℝ))
    (hG : IsClosed (G : Set (Matrix.orthogonalGroup n ℝ)))
    (y : ℕ → EuclideanSpace ℝ n) :
    ∃ (φ : ℕ → ℕ) (ζ : ℕ → EuclideanSpace ℝ n) (K : Subgroup (Matrix.orthogonalGroup n ℝ)),
      StrictMono φ ∧ K ≤ G ∧ IsClosed (K : Set (Matrix.orthogonalGroup n ℝ)) ∧
      Bornology.IsBounded (Set.range fun k ↦ Metric.infDist (ζ k) (orbit G (y (φ k)))) ∧
      (∀ k, isotropy G (ζ k) = K) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁⁻¹ * g₂ ∉ K →
        Tendsto (fun k ↦ ‖act g₁ (ζ k) - act g₂ (ζ k)‖) atTop atTop) ∧
      (Infinite (G ⧸ K.subgroupOf G) → ∀ m : ℕ, ∃ g : Fin m → G,
        ∀ i j : Fin m, i ≠ j →
          Tendsto (fun k ↦ ‖act (g i).1 (ζ k) - act (g j).1 (ζ k)‖) atTop atTop) := by
  classical
  obtain ⟨S, hS_sub, hS_rep⟩ := exists_finite_isotropy_representatives G hG
  let Adm (K : Subgroup (Matrix.orthogonalGroup n ℝ)) : Prop :=
    ∃ (φ : ℕ → ℕ) (ζ : ℕ → EuclideanSpace ℝ n), StrictMono φ ∧
      Bornology.IsBounded (Set.range fun k ↦ Metric.infDist (ζ k) (orbit G (y (φ k)))) ∧
      ∀ k, isotropy G (ζ k) = K
  let Sadm := S.filter (fun K ↦ Adm K)
  have hSadm_ne : Sadm.Nonempty := by
    choose rep hrepS hrep_conj using fun k : ℕ ↦ hS_rep (y k)
    choose gk hgkG hgk_eq using hrep_conj
    obtain ⟨K₀, hK₀S, φ, hφ_mono, hφ_eq⟩ := exists_strictMono_eq_of_finset S rep hrepS
    refine ⟨K₀, Finset.mem_filter.mpr ⟨hK₀S, φ, fun k ↦ act (gk (φ k)) (y (φ k)), hφ_mono, ?_,
      fun k ↦ by rw [isotropy_act (hgkG (φ k)), ← hgk_eq (φ k), hφ_eq k]⟩⟩
    have h0 : ∀ k, Metric.infDist (act (gk (φ k)) (y (φ k))) (orbit G (y (φ k))) = 0 :=
      fun k ↦ Metric.infDist_zero_of_mem (act_mem_orbit (hgkG (φ k)) (y (φ k)))
    simp only [h0]
    exact (Bornology.isBounded_singleton (x := (0 : ℝ))).subset
      (Set.range_subset_iff.mpr fun _ ↦ rfl)
  let SubConj (K₁ K₂ : Subgroup (Matrix.orthogonalGroup n ℝ)) : Prop :=
    ∃ g ∈ G, K₁.map (MulAut.conj g).toMonoidHom ≤ K₂
  have hSC_trans : ∀ A B C, SubConj A B → SubConj B C → SubConj A C :=
    fun A _ _ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ ↦
      ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, (map_conj_mul A g₂ g₁).symm ▸ (Subgroup.map_mono h₁).trans h₂⟩
  obtain ⟨K, hK_Sadm, hK_max⟩ := exists_maximal_of_strictOrder
    (fun K₁ K₂ ↦ SubConj K₁ K₂ ∧ ¬ SubConj K₂ K₁)
    (fun _ h ↦ h.2 h.1)
    (fun A B C hAB hBC ↦ ⟨hSC_trans A B C hAB.1 hBC.1,
      fun hCA ↦ hAB.2 (hSC_trans B C A hBC.1 hCA)⟩) hSadm_ne
  obtain ⟨hKS, φ, ζ, hφ_mono, hdist_bdd, hiso_K⟩ := Finset.mem_filter.mp hK_Sadm
  obtain ⟨hKG, hK_closed⟩ := hS_sub K hKS
  have hdiv_one : ∀ g ∈ G, g ∉ K →
      Tendsto (fun k ↦ ‖act g (ζ k) - ζ k‖) atTop atTop := fun g hgG hgK ↦ by
    by_contra hnot
    obtain ⟨M, ψ, hψ_mono, hψ_lt⟩ := exists_subseq_of_not_tendsto_atTop hnot
    let VK : Submodule ℝ (EuclideanSpace ℝ n) :=
      { carrier := {x | ∀ h ∈ K, act h x = x}
        add_mem' := fun hx hy h hh ↦ by rw [act_add, hx h hh, hy h hh]
        zero_mem' := fun h _ ↦ act_zero h
        smul_mem' := fun r _ hx h hh ↦ by rw [act_smul, hx h hh] }
    let W : Submodule ℝ (EuclideanSpace ℝ n) :=
      { carrier := {x | x ∈ VK ∧ act g x = x}
        add_mem' := fun hx hy ↦ ⟨VK.add_mem hx.1 hy.1, by rw [act_add, hx.2, hy.2]⟩
        zero_mem' := ⟨VK.zero_mem, act_zero g⟩
        smul_mem' := fun r _ hx ↦ ⟨VK.smul_mem r hx.1, by rw [act_smul, hx.2]⟩ }
    let T₀ : ↥(VK ⊓ Wᗮ) →ₗ[ℝ] EuclideanSpace ℝ n :=
      { toFun := fun x ↦ act g x.1 - x.1
        map_add' := fun _ _ ↦ by simp [act_add]; abel
        map_smul' := fun _ _ ↦ by simp [act_smul, smul_sub] }
    have hkerT₀ : LinearMap.ker T₀ = ⊥ := LinearMap.ker_eq_bot'.mpr fun ⟨x, hxVK, hxW⟩ hx0 ↦
      Subtype.ext (inner_self_eq_zero.mp (hxW x ⟨hxVK, sub_eq_zero.mp hx0⟩))
    obtain ⟨C_anti, _, hantiT₀⟩ := LinearMap.exists_antilipschitzWith T₀ hkerT₀
    let η : ℕ → EuclideanSpace ℝ n := fun j ↦ (W.orthogonalProjectionOnto (ζ (ψ j)) : _)
    have hη_dist : ∀ j, ‖ζ (ψ j) - η j‖ ≤ (C_anti : ℝ) * M := fun j ↦ by
      have hζVK : ζ (ψ j) ∈ VK := fun h hh ↦ (mem_isotropy_iff.mp ((hiso_K (ψ j)).symm ▸ hh)).2
      have hηW : η j ∈ W := (W.orthogonalProjectionOnto (ζ (ψ j))).2
      have hr : ζ (ψ j) - η j ∈ VK ⊓ Wᗮ :=
        ⟨VK.sub_mem hζVK hηW.1, Submodule.sub_starProjection_mem_orthogonal (ζ (ψ j))⟩
      have h1 := hantiT₀.le_mul_dist (⟨ζ (ψ j) - η j, hr⟩ : ↥(VK ⊓ Wᗮ)) 0
      simp only [dist_zero_right, map_zero] at h1
      have hT : T₀ ⟨ζ (ψ j) - η j, hr⟩ = act g (ζ (ψ j)) - ζ (ψ j) := by
        change act g (ζ (ψ j) - η j) - (ζ (ψ j) - η j) = _; rw [act_sub, hηW.2]; abel
      exact (hT ▸ h1).trans (mul_le_mul_of_nonneg_left (hψ_lt j).le C_anti.coe_nonneg)
    have hη_iso_K : ∀ j, K ≤ isotropy G (η j) := fun j h hh ↦
      ⟨hKG hh, (W.orthogonalProjectionOnto (ζ (ψ j))).2.1 h hh⟩
    have hη_iso_g : ∀ j, g ∈ isotropy G (η j) := fun j ↦
      ⟨hgG, (W.orthogonalProjectionOnto (ζ (ψ j))).2.2⟩
    choose rep' hrep'S hrep'_conj using fun j : ℕ ↦ hS_rep (η j)
    choose hj hhjG hhj_eq using hrep'_conj
    obtain ⟨K', hK'S, χ, hχ_mono, hχ_eq⟩ := exists_strictMono_eq_of_finset S rep' hrep'S
    have hK'_Sadm : K' ∈ Sadm := Finset.mem_filter.mpr ⟨hK'S,
      fun i ↦ φ (ψ (χ i)), fun i ↦ act (hj (χ i)) (η (χ i)),
      hφ_mono.comp (hψ_mono.comp hχ_mono), ?_,
      fun i ↦ by rw [isotropy_act (hhjG (χ i)), ← hhj_eq (χ i), hχ_eq i]⟩
    swap
    · obtain ⟨R, hR⟩ := hdist_bdd.subset_closedBall (0 : ℝ)
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + (C_anti : ℝ) * M)).subset ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [infDist_act_orbit (hhjG (χ i)), Metric.mem_closedBall, dist_zero_right,
        Real.norm_of_nonneg Metric.infDist_nonneg]
      have htri := Metric.infDist_le_infDist_add_dist (x := η (χ i)) (y := ζ (ψ (χ i)))
        (s := orbit G (y (φ (ψ (χ i)))))
      have hζR : Metric.infDist (ζ (ψ (χ i))) (orbit G (y (φ (ψ (χ i))))) ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right,
          Real.norm_of_nonneg Metric.infDist_nonneg] using hR ⟨ψ (χ i), rfl⟩
      rw [dist_comm, dist_eq_norm] at htri
      linarith [hη_dist (χ i)]
    have hK_le_K' : K.map (MulAut.conj (hj (χ 0))).toMonoidHom ≤ K' := by
      rw [← hχ_eq 0, hhj_eq (χ 0)]; exact Subgroup.map_mono (hη_iso_K (χ 0))
    have hSC_K'K : SubConj K' K := by
      by_contra hnr; exact hK_max K' hK'_Sadm ⟨⟨hj (χ 0), hhjG (χ 0), hK_le_K'⟩, hnr⟩
    rcases hSC_K'K with ⟨h', hh'G, hh'_le⟩
    have hself_eq := map_conj_eq_of_le_of_isClosed hK_closed
      (by rw [map_conj_mul]; exact (Subgroup.map_mono hK_le_K').trans hh'_le)
    have hg_K' : (MulAut.conj (hj (χ 0))) g ∈ K' := by
      rw [← hχ_eq 0, hhj_eq (χ 0)]; exact ⟨g, hη_iso_g (χ 0), rfl⟩
    have hg_conj_K : (MulAut.conj (h' * hj (χ 0))) g ∈ K := by
      simpa [MulAut.conj_apply, mul_assoc] using hh'_le ⟨_, hg_K', rfl⟩
    rw [← hself_eq] at hg_conj_K
    rcases hg_conj_K with ⟨k, hkK, hkeq⟩
    exact hgK (((MulAut.conj (h' * hj (χ 0))).injective hkeq) ▸ hkK)
  have hdiv_pair : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁⁻¹ * g₂ ∉ K →
      Tendsto (fun k ↦ ‖act g₁ (ζ k) - act g₂ (ζ k)‖) atTop atTop :=
    fun g₁ hg₁ g₂ hg₂ hnotK ↦
      (hdiv_one (g₁⁻¹ * g₂) (G.mul_mem (G.inv_mem hg₁) hg₂) hnotK).congr fun k ↦ by
        calc ‖act (g₁⁻¹ * g₂) (ζ k) - ζ k‖ = ‖act g₁ (act (g₁⁻¹ * g₂) (ζ k) - ζ k)‖ :=
              (norm_act g₁ _).symm
          _ = ‖act g₂ (ζ k) - act g₁ (ζ k)‖ := by rw [act_sub, ← act_mul, mul_inv_cancel_left]
          _ = ‖act g₁ (ζ k) - act g₂ (ζ k)‖ := norm_sub_rev _ _
  refine ⟨φ, ζ, K, hφ_mono, hKG, hK_closed, hdist_bdd, hiso_K, hdiv_pair, fun hinf m ↦ ?_⟩
  let emb : ℕ ↪ G ⧸ K.subgroupOf G := Infinite.natEmbedding _
  refine ⟨fun i ↦ Quotient.out (emb i.1), fun i j hij ↦
    hdiv_pair _ (Quotient.out (emb i.1)).2 _ (Quotient.out (emb j.1)).2 fun hmemK ↦ ?_⟩
  exact hij (Fin.ext (emb.injective <| by
    rw [← Quotient.out_eq (emb i.1), ← Quotient.out_eq (emb j.1)]
    exact QuotientGroup.eq.mpr hmemK))

end OrbitConcentrationSplitting

section Witnesses

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp]
theorem orbit_bot (x : EuclideanSpace ℝ n) :
    orbit (⊥ : Subgroup (Matrix.orthogonalGroup n ℝ)) x = {x} := by
  ext y; simp [eq_comm]

@[simp]
theorem isotropy_bot (x : EuclideanSpace ℝ n) :
    isotropy (⊥ : Subgroup (Matrix.orthogonalGroup n ℝ)) x = ⊥ := by
  ext g
  simp only [mem_isotropy_iff, Subgroup.mem_bot, and_iff_left_iff_imp]
  rintro rfl; exact act_one x

/-- Base-case witness for `Matrix.orthogonalGroup.exists_subseq_orbit_splitting` at `G = ⊥`:
the trivial subsequence `id`, `ζ = y`, and `K = ⊥` satisfy all splitting conclusions. -/
theorem subseq_orbit_splitting_bot (y : ℕ → EuclideanSpace ℝ n) :
    let G : Subgroup (Matrix.orthogonalGroup n ℝ) := ⊥
    StrictMono (id : ℕ → ℕ) ∧ (⊥ : Subgroup _) ≤ G ∧
      IsClosed ((⊥ : Subgroup (Matrix.orthogonalGroup n ℝ)) : Set (Matrix.orthogonalGroup n ℝ)) ∧
      Bornology.IsBounded (Set.range fun k ↦ Metric.infDist (y k) (orbit G (y k))) ∧
      (∀ k, isotropy G (y k) = ⊥) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁⁻¹ * g₂ ∉ (⊥ : Subgroup _) →
        Tendsto (fun k ↦ ‖act g₁ (y k) - act g₂ (y k)‖) atTop atTop) := by
  refine ⟨strictMono_id, le_rfl, by simp [Subgroup.coe_bot], ?_, fun k ↦ isotropy_bot (y k), ?_⟩
  · have h0 : ∀ k, Metric.infDist (y k) (orbit (⊥ : Subgroup _) (y k)) = 0 := fun k ↦
      Metric.infDist_zero_of_mem (self_mem_orbit _ _)
    simp only [h0]
    exact (Bornology.isBounded_singleton (x := (0 : ℝ))).subset
      (Set.range_subset_iff.mpr fun _ ↦ rfl)
  · intro g₁ hg₁ g₂ hg₂ hnot
    rw [Subgroup.mem_bot.mp hg₁, Subgroup.mem_bot.mp hg₂] at hnot
    exact (hnot (by simp)).elim

/-- Nontrivial closed cyclic subgroup witness in `Matrix.orthogonalGroup (Fin 2) ℝ`: the order-`4`
quarter-turn rotation subgroup is closed and has an orbit of cardinality `4` with trivial
stabilizer. -/
theorem exists_isClosed_cyclic_orbit_card_four_finTwo :
    ∃ (G : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ)) (x : EuclideanSpace ℝ (Fin 2)),
      IsClosed (G : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) ∧
      isotropy G x = ⊥ ∧ ENat.card (orbit G x) = 4 := by
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  have hRmem : Rmat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [Rmat, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]
  let R : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨Rmat, hRmem⟩
  have hR4 : R ^ 4 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Rmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  let G : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) := Subgroup.zpowers R
  have hG_eq : (G : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) = {1, R, R ^ 2, R ^ 3} := by
    ext g
    simp only [G, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hm
      have hmod : R ^ m = R ^ (m % 4) := by
        calc R ^ m = R ^ ((4 : ℤ) * (m / 4) + m % 4) := by congr 1; omega
          _ = (R ^ (4 : ℤ)) ^ (m / 4) * R ^ (m % 4) := by rw [_root_.zpow_add, _root_.zpow_mul]
          _ = R ^ (m % 4) := by rw [show R ^ (4 : ℤ) = 1 by simpa using hR4]; simp
      rw [hmod]
      have hge : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      have hlt : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
      interval_cases h : m % 4
      · left; simp
      · right; left; simp
      · right; right; left; rfl
      · right; right; right; rfl
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by rfl⟩
      · exact ⟨3, by rfl⟩
  have hG_closed : IsClosed (G : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) :=
    hG_eq ▸ ((((Set.finite_singleton _).insert _).insert _).insert _).isClosed
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hiso : isotropy G x = ⊥ := by
    ext g
    simp only [mem_isotropy_iff, Subgroup.mem_bot]
    refine ⟨fun ⟨hgG, hfix⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨G.one_mem, act_one x⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfix
    rcases (hG_eq ▸ hgG : g ∈ ({1, R, R ^ 2, R ^ 3} : Set _)) with rfl | rfl | rfl | rfl
    · rfl
    · simp [x, R, Rmat, act_apply] at h0
    · simp [x, R, Rmat, act_apply, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at h0
      norm_num at h0
    · simp [x, R, Rmat, act_apply, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at h0
  have hcard : ENat.card (orbit G x) = 4 := by
    let F4 : Finset (Matrix.orthogonalGroup (Fin 2) ℝ) := {1, R, R ^ 2, R ^ 3}
    have hne : ∀ a b : Matrix.orthogonalGroup (Fin 2) ℝ,
        ((a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∨
         (a : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ (b : Matrix (Fin 2) (Fin 2) ℝ) 1 0) → a ≠ b :=
      fun a b h hab ↦ by subst hab; rcases h with h | h <;> exact h rfl
    have hdistinct : F4.card = 4 := by
      simp [F4,
        hne 1 R (Or.inl (by simp [R, Rmat])),
        hne 1 (R ^ 2) (Or.inl (by
          simp [R, Rmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)),
        hne 1 (R ^ 3) (Or.inl (by simp [R, Rmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two])),
        hne R (R ^ 2) (Or.inl (by simp [R, Rmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two])),
        hne R (R ^ 3) (Or.inr (by
          simp [R, Rmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)),
        hne (R ^ 2) (R ^ 3) (Or.inl (by
          simp [R, Rmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]))]
    have hG_card : ENat.card G = 4 := by
      rw [show ENat.card G = ENat.card (G : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) from rfl,
        show (G : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) = (F4 : Set _) by simpa [F4] using hG_eq,
        ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hdistinct]
      rfl
    rw [orbit_card_eq_index, hiso,
      show (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ)).subgroupOf G = ⊥ by
        ext ⟨_, _⟩; simp,
      ENat.card_congr (QuotientGroup.quotientBot (G := G)).toEquiv, hG_card]
  exact ⟨G, x, hG_closed, hiso, hcard⟩

private def pythAB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => let p := pythAB m; (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private theorem pythAB_mod5 : ∀ m ≥ 1, (pythAB m).1 % 5 = 3 ∧ (pythAB m).2 % 5 = 4 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      obtain ⟨h1, h2⟩ := ih (Nat.succ_pos m)
      have ha : (pythAB (m + 1)).1 = 5 * ((pythAB (m + 1)).1 / 5) + 3 := by omega
      have hb : (pythAB (m + 1)).2 = 5 * ((pythAB (m + 1)).2 / 5) + 4 := by omega
      change (3 * (pythAB (m + 1)).1 - 4 * (pythAB (m + 1)).2) % 5 = 3 ∧
        (4 * (pythAB (m + 1)).1 + 3 * (pythAB (m + 1)).2) % 5 = 4
      rw [ha, hb]; omega

private theorem pyth_rot_pow_eq (Rmat : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : Rmat 0 0 = 3 / 5) (h01 : Rmat 0 1 = -4 / 5)
    (h10 : Rmat 1 0 = 4 / 5) (h11 : Rmat 1 1 = 3 / 5) (m : ℕ) :
    (Rmat ^ m) 0 0 = ((pythAB m).1 : ℝ) / 5 ^ m ∧
    (Rmat ^ m) 0 1 = -((pythAB m).2 : ℝ) / 5 ^ m ∧
    (Rmat ^ m) 1 0 = ((pythAB m).2 : ℝ) / 5 ^ m ∧
    (Rmat ^ m) 1 1 = ((pythAB m).1 : ℝ) / 5 ^ m := by
  induction m with
  | zero => simp [pythAB]
  | succ m ih =>
    obtain ⟨a, b, c, d⟩ := ih
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, h00, h01, h10, h11,
      pythAB, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- Hypothesis-sharpness witness for `exists_stabilizes_of_antitone_isClosed`:
dropping closedness yields a strictly descending antitone chain of subgroups of
`Matrix.orthogonalGroup (Fin 2) ℝ` generated by dyadic powers of the `(3/5, 4/5)` Pythagorean
rotation that never stabilizes. -/
theorem exists_antitone_not_isClosed_not_stabilizes_finTwo :
    ∃ H : ℕ → Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ),
      Antitone H ∧ (∀ k₀ : ℕ, ∃ k ≥ k₀, H k ≠ H k₀) ∧
      (∃ k : ℕ, ¬ IsClosed (H k : Set (Matrix.orthogonalGroup (Fin 2) ℝ))) := by
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 3 / 5 | 0, 1 => -4 / 5 | 1, 0 => 4 / 5 | 1, 1 => 3 / 5 | _, _ => 0
  have hRmem : Rmat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rmat, Function.swap, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let R : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨Rmat, hRmem⟩
  have hR_pow_ne : ∀ m ≥ 1, R ^ m ≠ 1 := fun m hm heq ↦ by
    have h10 : (Rmat ^ m) 1 0 = 0 := by
      simpa [R] using congrArg
        (fun g : Matrix.orthogonalGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) heq
    rw [(pyth_rot_pow_eq Rmat rfl rfl rfl rfl m).2.2.1] at h10
    have hb0 : (pythAB m).2 = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp h10).resolve_right (by positivity : (5 : ℝ) ^ m ≠ 0)
    have := (pythAB_mod5 m hm).2; omega
  have hR_zpow_ne : ∀ z : ℤ, z ≠ 0 → R ^ z ≠ 1 := fun z hz heq ↦ by
    rcases Int.lt_or_gt_of_ne hz with hlt | hgt
    · exact hR_pow_ne (-z).toNat (by omega) <| by
        calc R ^ (-z).toNat = R ^ ((-z).toNat : ℤ) := (zpow_natCast R _).symm
          _ = R ^ (-z) := by rw [Int.toNat_of_nonneg (neg_pos.mpr hlt).le]
          _ = 1 := by rw [_root_.zpow_neg, heq, inv_one]
    · exact hR_pow_ne z.toNat (by omega) <| by
        calc R ^ z.toNat = R ^ (z.toNat : ℤ) := (zpow_natCast R _).symm
          _ = 1 := by rw [Int.toNat_of_nonneg hgt.le, heq]
  let H : ℕ → Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    fun k ↦ Subgroup.zpowers (R ^ (2 ^ k))
  have hanti : Antitone H := antitone_nat_of_succ_le fun k ↦ by
    rw [Subgroup.zpowers_le]
    have hsq : R ^ (2 ^ (k + 1)) = (R ^ (2 ^ k)) ^ (2 : ℤ) := by
      calc R ^ (2 ^ (k + 1)) = R ^ (2 ^ k * 2) := by rw [pow_succ]
        _ = (R ^ (2 ^ k)) ^ 2 := pow_mul R (2 ^ k) 2
        _ = (R ^ (2 ^ k)) ^ (2 : ℤ) := (zpow_natCast _ 2).symm
    rw [hsq]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) 2
  have hnot_stab : ∀ k₀ : ℕ, ∃ k ≥ k₀, H k ≠ H k₀ := fun k₀ ↦
    ⟨k₀ + 1, Nat.le_succ k₀, fun heq ↦ by
      rcases Subgroup.mem_zpowers_iff.mp (heq.symm ▸ Subgroup.mem_zpowers _ :
          R ^ (2 ^ k₀) ∈ H (k₀ + 1)) with ⟨z, hz⟩
      refine hR_zpow_ne ((2 ^ (k₀ + 1) : ℤ) * z - (2 ^ k₀ : ℤ))
        (by rw [show (2 ^ (k₀ + 1) : ℤ) * z - (2 ^ k₀ : ℤ) = (2 ^ k₀ : ℤ) * (2 * z - 1) by ring]
            exact mul_ne_zero (by positivity) (by omega)) ?_
      calc R ^ ((2 ^ (k₀ + 1) : ℤ) * z - (2 ^ k₀ : ℤ))
            = (R ^ (2 ^ (k₀ + 1) : ℤ)) ^ z * (R ^ (2 ^ k₀ : ℤ))⁻¹ := by
              rw [_root_.zpow_sub, _root_.zpow_mul]
        _ = (R ^ (2 ^ (k₀ + 1))) ^ z * (R ^ (2 ^ k₀))⁻¹ := by
              rw [show (2 ^ (k₀ + 1) : ℤ) = ((2 ^ (k₀ + 1) : ℕ) : ℤ) by push_cast; rfl,
                show (2 ^ k₀ : ℤ) = ((2 ^ k₀ : ℕ) : ℤ) by push_cast; rfl,
                zpow_natCast, zpow_natCast]
        _ = 1 := by rw [hz, mul_inv_cancel]⟩
  refine ⟨H, hanti, hnot_stab, ?_⟩
  by_contra hall; push Not at hall
  obtain ⟨k₀, hk₀⟩ := exists_stabilizes_of_antitone_isClosed H hanti hall
  obtain ⟨k, hk, hne⟩ := hnot_stab k₀
  exact hne (hk₀ k hk)

end Witnesses

end Matrix.orthogonalGroup
