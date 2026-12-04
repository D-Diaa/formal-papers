module

public import PaperLib.Analysis.Normed.AffineCocycle
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.RepresentationTheory.BanachPropertyT.Defs
public import Mathlib.GroupTheory.Commutator.Basic

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.MeasureTheory.Function.Lp.RightTranslation

/-!
# Banach Fixed-Point Property `(F_E)`, Lattice Induction, and Quasi-Cocycles `(FF_E)`

This module develops Banach fixed-point property `(F_E)` (Bader--Furman--Gelander--Monod),
Banach property `(FF_E)` via quasi-$1$-cocycles (Mimura / de Laat--Mimura--de la Salle),
reflexive Howe--Moore and metric Mautner inheritance principles, and $L^2$-induction for
lattices in locally compact groups.

## Main declarations

- **Property `(F_E)`**: `IsStronglyContinuousAffine`, `HasBanachPropertyF`,
  `hasBanachPropertyF_iff_bounded_cocycle`,
  `hasBanachPropertyF_of_forall_uniformConvex_of_isSuperReflexive`,
  `hasBanachPropertyF_forall_superReflexive_iff_uniformConvex`,
  `HasBanachPropertyF.of_surjective_continuousHom`,
  `hasBanachPropertyF_forall_uniformConvex_of_quotient_finite_normal`,
  `cocycle_mem_complementSubmodule_of_commutator_eq_top`,
  `hasBanachPropertyF_of_commutator_eq_top_of_complement`,
  `hasBanachPropertyF_of_commutator_eq_top_of_no_invariants`,
  `hasBanachPropertyF_forall_uniformConvex_iff_no_invariants_of_commutator_eq_top`.
- **Commuting subgroups**:
  `exists_fixedPoint_right_of_commute_of_not_hasAlmostInvariantVectors`.
- **Lattice inheritance**: `hasBanachPropertyF_of_lattice`, `fundDomainProj`,
  `fundDomainCocycle`, `IsTwoIntegrableLattice`, `hasBanachPropertyF_lattice_of_isTwoIntegrable`,
  `hasBanachPropertyF_lattice_forall_uniformConvex_of_isTwoIntegrable`.
- **Reflexive Howe--Moore & metric Mautner**: `HasReflexiveHoweMooreProperty`,
  `HasReflexiveHoweMooreProperty.invariantSubmodule_eq_of_not_isCompact_closure`,
  `HasReflexiveHoweMooreProperty.complementSubmodule_eq_of_not_isCompact_closure`,
  `HasReflexiveHoweMooreProperty.hasBanachPropertyT_of_subgroup`, `HasMetricMautnerProperty`,
  `HasMetricMautnerProperty.exists_fixedPoint_affine_of_subgroup_fixedPoint`.
- **Quasi-$1$-cocycles & `(FF_E)`**: `IsQuasiCocycle`, `HasBanachPropertyFF`,
  `HasBanachPropertyFF.hasBanachPropertyF`,
  `hasBanachPropertyFF_forall_superReflexive_iff_uniformConvex`.
- **Witnesses**: `hasBanachPropertyF_of_finite`, `hasBanachPropertyFF_of_finite`,
  `hasBanachPropertyF_and_FF_units_int_real`, `not_hasBanachPropertyF_int_real`,
  `not_hasBanachPropertyFF_int_real`, `hasReflexiveHoweMooreProperty_of_compactSpace`,
  `hasMetricMautnerProperty_of_compactSpace`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace BanachPropertyT

universe u v

private lemma exists_fixedPoint_of_finite_affine {H E : Type*} [Group H] [Finite H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : H →* (E ≃ᵃⁱ[ℝ] E)) :
    ∃ x : E, ∀ h : H, ρ h x = x := by
  have : Fintype H := Fintype.ofFinite H
  have hcard : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(Fintype.card H : ℝ)⁻¹ • ∑ g : H, ρ g 0, fun h ↦ ?_⟩
  rw [AffineIsometryEquiv.apply_eq, map_smul, map_sum,
    show AffineIsometryEquiv.cocycle ρ h =
      (Fintype.card H : ℝ)⁻¹ • ∑ _g : H, AffineIsometryEquiv.cocycle ρ h by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hcard.ne', one_smul], ← smul_add, ← Finset.sum_add_distrib]
  congr 1; refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  rw [← AffineIsometryEquiv.apply_eq]; change ρ h (ρ g 0) = ρ (h * g) 0; rw [map_mul]; rfl

private lemma conjAction_constVAdd_neg_apply {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (x₀ : E) (g : G) (v : E) :
    AffineIsometryEquiv.conjAction (AffineIsometryEquiv.constVAdd ℝ E (-x₀)) ρ g v =
      ρ g (v + x₀) - x₀ := by
  have hsymm : (AffineIsometryEquiv.constVAdd ℝ E (-x₀)).symm v = v + x₀ :=
    (AffineIsometryEquiv.constVAdd ℝ E (-x₀)).symm_apply_eq.mpr
      (by simp [AffineIsometryEquiv.coe_constVAdd])
  rw [AffineIsometryEquiv.conjAction_apply, hsymm]
  simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]; abel

private lemma invariantSubmodule_complementRep_eq_bot {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    NormedSpace.invariantSubmodule (complementRep π) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  have hw_inv : w.1 ∈ NormedSpace.invariantSubmodule π :=
    (NormedSpace.mem_invariantSubmodule_iff π).mpr fun g ↦ by
      rw [← complementRep_apply π g w]
      exact congrArg Subtype.val ((NormedSpace.mem_invariantSubmodule_iff _).mp hw g)
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp
    ((NormedSpace.isCompl_invariantSubmodule_complementSubmodule hE π).inf_eq_bot ▸
      ⟨hw_inv, w.2⟩))

/-! ### 1. Strongly Continuous Affine Isometric Actions and Banach Property `(F_E)` -/

section PropertyF

section
variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine isometric action `ρ : G →* (E ≃ᵃⁱ[ℝ] E)` is strongly continuous when every orbit
map `g ↦ ρ g x` is continuous. -/
def IsStronglyContinuousAffine (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) : Prop :=
  ∀ x : E, Continuous fun g : G ↦ ρ g x

theorem isStronglyContinuousAffine_def (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) :
    IsStronglyContinuousAffine ρ = ∀ x : E, Continuous fun g : G ↦ ρ g x := by rfl

@[simp, grind =]
theorem isStronglyContinuousAffine_iff (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) :
    IsStronglyContinuousAffine ρ ↔ ∀ x : E, Continuous fun g : G ↦ ρ g x := by rfl

/-- Every affine isometric action of a discrete group is strongly continuous. -/
theorem IsStronglyContinuousAffine.of_discreteTopology [DiscreteTopology G]
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) : IsStronglyContinuousAffine ρ := fun _ ↦ continuous_of_discreteTopology

/-- Precomposition with a continuous group homomorphism preserves strong continuity of an affine
isometric action. -/
theorem IsStronglyContinuousAffine.comp_continuousMonoidHom {H : Type*} [Group H]
    [TopologicalSpace H] {ρ : G →* (E ≃ᵃⁱ[ℝ] E)} (hρ : IsStronglyContinuousAffine ρ)
    (φ : H →* G) (hφ : Continuous φ) : IsStronglyContinuousAffine (ρ.comp φ) :=
  fun x ↦ (hρ x).comp hφ

/-- Restricting a strongly continuous affine isometric action to a subgroup preserves strong
continuity. -/
theorem IsStronglyContinuousAffine.restrict {ρ : G →* (E ≃ᵃⁱ[ℝ] E)}
    (hρ : IsStronglyContinuousAffine ρ) (H : Subgroup G) :
    IsStronglyContinuousAffine (ρ.comp H.subtype) :=
  hρ.comp_continuousMonoidHom H.subtype continuous_subtype_val

/-- The linear part of a strongly continuous affine isometric action is strongly continuous. -/
theorem IsStronglyContinuousAffine.linearPart {ρ : G →* (E ≃ᵃⁱ[ℝ] E)}
    (hρ : IsStronglyContinuousAffine ρ) :
    IsStronglyContinuous (AffineIsometryEquiv.linearPart ρ) := by
  rw [isStronglyContinuous_iff]; intro v
  have heq : (fun g : G ↦ AffineIsometryEquiv.linearPart ρ g v) = fun g : G ↦ ρ g v - ρ g 0 :=
    funext fun g ↦ by
      rw [AffineIsometryEquiv.apply_eq, AffineIsometryEquiv.cocycle_apply, add_sub_cancel_right]
  rw [heq]; exact (hρ v).sub (hρ 0)

/-- The translation cocycle of a strongly continuous affine isometric action is continuous. -/
theorem IsStronglyContinuousAffine.cocycle {ρ : G →* (E ≃ᵃⁱ[ℝ] E)}
    (hρ : IsStronglyContinuousAffine ρ) : Continuous (AffineIsometryEquiv.cocycle ρ) := by
  rw [AffineIsometryEquiv.cocycle_def]; exact hρ 0

/-- An affine isometric action is strongly continuous if and only if both its linear part and its
translation cocycle are continuous. -/
theorem isStronglyContinuousAffine_iff_linearPart_cocycle (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) :
    IsStronglyContinuousAffine ρ ↔
      IsStronglyContinuous (AffineIsometryEquiv.linearPart ρ) ∧
        Continuous (AffineIsometryEquiv.cocycle ρ) := by
  refine ⟨fun h ↦ ⟨h.linearPart, h.cocycle⟩, fun ⟨hπ, hc⟩ x ↦ ?_⟩
  rw [show (fun g : G ↦ ρ g x) =
      fun g : G ↦ AffineIsometryEquiv.linearPart ρ g x + AffineIsometryEquiv.cocycle ρ g from
    funext fun g ↦ AffineIsometryEquiv.apply_eq ρ g x]
  exact ((isStronglyContinuous_iff _).mp hπ x).add hc

private lemma isStronglyContinuousAffine_ofLinearCocycle (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E)
    (hc : ∀ g h : G, c (g * h) = π g (c h) + c g) (hπ : IsStronglyContinuous π)
    (hc_cont : Continuous c) :
    IsStronglyContinuousAffine (AffineIsometryEquiv.ofLinearCocycle π c hc) :=
  (isStronglyContinuousAffine_iff_linearPart_cocycle _).mpr
    ⟨by simpa only [AffineIsometryEquiv.linearPart_ofLinearCocycle] using hπ,
     by simpa only [AffineIsometryEquiv.cocycle_ofLinearCocycle] using hc_cont⟩

variable (G E) in
/-- A topological group `G` has *Banach property `(F_E)`* with respect to a real normed space `E`
when every strongly continuous affine isometric action of `G` on `E` admits a global fixed point. -/
def HasBanachPropertyF : Prop :=
  ∀ (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), IsStronglyContinuousAffine ρ → ∃ x : E, ∀ g : G, ρ g x = x

theorem hasBanachPropertyF_def : HasBanachPropertyF G E =
    ∀ (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), IsStronglyContinuousAffine ρ → ∃ x : E, ∀ g : G, ρ g x = x := by rfl

@[simp, grind =]
theorem hasBanachPropertyF_iff : HasBanachPropertyF G E ↔
    ∀ (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), IsStronglyContinuousAffine ρ → ∃ x : E, ∀ g : G, ρ g x = x := by rfl

/-- On a reflexive real normed space `E`, Banach property `(F_E)` is equivalent to uniform
boundedness of every continuous 1-cocycle into any strongly continuous linear isometric
representation. -/
theorem hasBanachPropertyF_iff_bounded_cocycle
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasBanachPropertyF G E ↔
      ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E),
        IsStronglyContinuous π → Continuous c →
        (∀ g h : G, c (g * h) = c g + π g (c h)) → Bornology.IsBounded (Set.range c) := by
  refine ⟨fun hF π c hπ hc_cont hc_coc ↦ ?_, fun hBdd ρ hρ ↦
    NormedSpace.exists_fixedPoint_of_bounded_orbit_reflexive hE ρ ⟨0, by
      simpa only [AffineIsometryEquiv.cocycle_def] using
        hBdd (AffineIsometryEquiv.linearPart ρ) (AffineIsometryEquiv.cocycle ρ)
          hρ.linearPart hρ.cocycle fun g h ↦
            (AffineIsometryEquiv.cocycle_mul ρ g h).trans (add_comm _ _)⟩⟩
  let ρ := AffineIsometryEquiv.ofLinearCocycle π c fun g h ↦ (hc_coc g h).trans (add_comm _ _)
  obtain ⟨x, hx⟩ := hF ρ (isStronglyContinuousAffine_ofLinearCocycle π c _ hπ hc_cont)
  simpa only [ρ, AffineIsometryEquiv.cocycle_ofLinearCocycle] using
    AffineIsometryEquiv.isBounded_range_cocycle_of_fixedPoint ρ hx

private noncomputable def conjLinearRep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (e : E ≃L[ℝ] F) (he : ∀ (g : G) (x : E), ‖e (π g x)‖ = ‖e x‖) :
    G →* (F ≃ₗᵢ[ℝ] F) where
  toFun g :=
    { toFun := fun y ↦ e (π g (e.symm y)), invFun := fun y ↦ e (π g⁻¹ (e.symm y))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      left_inv := fun y ↦ by
        dsimp only; rw [e.symm_apply_apply]
        have hmul : π g⁻¹ (π g (e.symm y)) = π (g⁻¹ * g) (e.symm y) := by rw [map_mul]; rfl
        rw [hmul, inv_mul_cancel, map_one]; simp
      right_inv := fun y ↦ by
        dsimp only; rw [e.symm_apply_apply]
        have hmul : π g (π g⁻¹ (e.symm y)) = π (g * g⁻¹) (e.symm y) := by rw [map_mul]; rfl
        rw [hmul, mul_inv_cancel, map_one]; simp
      norm_map' := fun y ↦ by
        change ‖e (π g (e.symm y))‖ = ‖y‖; rw [he g (e.symm y), e.apply_symm_apply] }
  map_one' := by ext y; change e (π 1 (e.symm y)) = y; rw [map_one]; simp
  map_mul' g h := by
    ext y; change e (π (g * h) (e.symm y)) = e (π g (e.symm (e (π h (e.symm y)))))
    rw [map_mul, e.symm_apply_apply]; rfl

/-- Banach property `(F_E)` passes to continuous surjective homomorphic images. -/
theorem HasBanachPropertyF.of_surjective_continuousHom {Q : Type*} [Group Q] [TopologicalSpace Q]
    (hG : HasBanachPropertyF G E) (φ : G →* Q) (hφ_cont : Continuous φ)
    (hφ_surj : Surjective φ) : HasBanachPropertyF Q E := fun ρ hρ ↦
  let ⟨x, hx⟩ := hG (ρ.comp φ) (hρ.comp_continuousMonoidHom φ hφ_cont)
  ⟨x, fun q ↦ let ⟨g, hg⟩ := hφ_surj q; hg ▸ hx g⟩

end

section
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- If a topological group `G` has Banach property `(F_N)` for every complete uniformly convex space
`N : Type u`, then `G` has Banach property `(F_E)` for every complete super-reflexive space
`E : Type u`. -/
theorem hasBanachPropertyF_of_forall_uniformConvex_of_isSuperReflexive
    (hUC : ∀ (N : Type u) [NormedAddCommGroup N] [NormedSpace ℝ N]
      [CompleteSpace N] [UniformConvexSpace N], HasBanachPropertyF G N)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : NormedSpace.IsSuperReflexive E) : HasBanachPropertyF G E := fun ρ hρ ↦ by
  let π := AffineIsometryEquiv.linearPart ρ; let c := AffineIsometryEquiv.cocycle ρ
  obtain ⟨N, _, _, _, _, e, he_norm⟩ := hE.exists_invariant_uniformConvex_equiv π
  let π_N := conjLinearRep π e he_norm; let c_N : G → N := fun g ↦ e (c g)
  let ρ_N := AffineIsometryEquiv.ofLinearCocycle π_N c_N fun g h ↦ by
    change e (c (g * h)) = e (π g (e.symm (e (c h)))) + e (c g); rw [e.symm_apply_apply]
    simpa only [c, π, map_add] using congrArg e (AffineIsometryEquiv.cocycle_mul ρ g h)
  obtain ⟨y, hy⟩ := hUC N ρ_N (isStronglyContinuousAffine_ofLinearCocycle π_N c_N _
    ((isStronglyContinuous_iff _).mpr fun y ↦
      e.continuous.comp ((isStronglyContinuous_iff _).mp hρ.linearPart (e.symm y)))
    (e.continuous.comp hρ.cocycle))
  refine ⟨e.symm y, fun g ↦ e.injective ?_⟩
  have h1 := hy g; rw [AffineIsometryEquiv.ofLinearCocycle_apply] at h1
  change e (AffineIsometryEquiv.linearPart ρ g (e.symm y)) + e (c g) = y at h1
  rw [AffineIsometryEquiv.apply_eq, map_add, e.apply_symm_apply]; exact h1

/-- Banach property `(F)` for all complete super-reflexive spaces in universe `u` is equivalent to
Banach property `(F)` for all complete uniformly convex spaces in universe `u`. -/
theorem hasBanachPropertyF_forall_superReflexive_iff_uniformConvex :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E → HasBanachPropertyF G E) ↔
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyF G E) :=
  ⟨fun hSR E _ _ _ _ ↦ hSR E (NormedSpace.isSuperReflexive_of_uniformConvexSpace E),
    fun hUC _ _ _ _ hE ↦ hasBanachPropertyF_of_forall_uniformConvex_of_isSuperReflexive hUC hE⟩

end

variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasBanachPropertyF_of_quotient_finite_normal (N : Subgroup G) [hN : N.Normal]
    [Finite N] [IsTopologicalGroup G]
    (hQ : ∀ (S : Submodule ℝ E), IsClosed (S : Set E) → HasBanachPropertyF (G ⧸ N) S) :
    HasBanachPropertyF G E := fun ρ hρ ↦ by
  obtain ⟨x₀, hx₀_fix⟩ := exists_fixedPoint_of_finite_affine (ρ.comp N.subtype)
  let ρ' := AffineIsometryEquiv.conjAction (AffineIsometryEquiv.constVAdd ℝ E (-x₀)) ρ
  have hρ'_apply : ∀ g v, ρ' g v = ρ g (v + x₀) - x₀ := conjAction_constVAdd_neg_apply ρ x₀
  have hρ'_cont : IsStronglyContinuousAffine ρ' := fun v ↦ by
    simp_rw [hρ'_apply]; exact (hρ (v + x₀)).sub continuous_const
  have hρ'_N_zero : ∀ n : N, AffineIsometryEquiv.cocycle ρ' n.1 = 0 := fun n ↦ by
    rw [AffineIsometryEquiv.cocycle_apply, hρ'_apply, zero_add, sub_eq_zero]; exact hx₀_fix n
  let π := AffineIsometryEquiv.linearPart ρ'
  let S : Submodule ℝ E := NormedSpace.invariantSubmodule (π.comp N.subtype)
  have hS_lin : ∀ (g : G) (v : E), v ∈ S → π g v ∈ S := fun g v hv ↦
    (NormedSpace.mem_invariantSubmodule_iff _).mpr fun n ↦ by
      have h1 := (NormedSpace.mem_invariantSubmodule_iff _).mp hv
        ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩
      change (π n.1 * π g) v = π g v
      rw [← map_mul, show n.1 * g = g * (g⁻¹ * n.1 * g) by group, map_mul]; exact congrArg (π g) h1
  have hS_coc : ∀ g : G, AffineIsometryEquiv.cocycle ρ' g ∈ S := fun g ↦
    (NormedSpace.mem_invariantSubmodule_iff _).mpr fun n ↦ by
      change π n.1 (AffineIsometryEquiv.cocycle ρ' g) = AffineIsometryEquiv.cocycle ρ' g
      rw [← add_zero (π n.1 _), ← hρ'_N_zero n, ← AffineIsometryEquiv.cocycle_mul,
        show n.1 * g = g * (g⁻¹ * n.1 * g) by group, AffineIsometryEquiv.cocycle_mul,
        hρ'_N_zero ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩, map_zero, zero_add]
  let σ₀ : G →* (S ≃ᵃⁱ[ℝ] S) := AffineIsometryEquiv.ofLinearCocycle (subrepresentation π S hS_lin)
    (fun g ↦ ⟨AffineIsometryEquiv.cocycle ρ' g, hS_coc g⟩) fun g h ↦ Subtype.ext (by
      rw [Submodule.coe_add, subrepresentation_apply]; exact AffineIsometryEquiv.cocycle_mul ρ' g h)
  let σ : (G ⧸ N) →* (S ≃ᵃⁱ[ℝ] S) := QuotientGroup.lift N σ₀ fun n hn ↦ by
    ext v; change (σ₀ n v : E) = v.1
    rw [AffineIsometryEquiv.ofLinearCocycle_apply, Submodule.coe_add, subrepresentation_apply]
    change π n v.1 + AffineIsometryEquiv.cocycle ρ' n = v.1
    rw [hρ'_N_zero ⟨n, hn⟩, add_zero]
    exact (NormedSpace.mem_invariantSubmodule_iff _).mp v.2 ⟨n, hn⟩
  have hσ_cont : IsStronglyContinuousAffine σ := fun v ↦
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr (Continuous.subtype_mk
      ((show (fun g : G ↦ (σ (QuotientGroup.mk g) v : E)) = fun g : G ↦ ρ' g v.1 from
        funext fun g ↦ by
          change (σ₀ g v : E) = ρ' g v.1
          rw [AffineIsometryEquiv.ofLinearCocycle_apply, Submodule.coe_add,
            subrepresentation_apply, AffineIsometryEquiv.apply_eq]) ▸ hρ'_cont v.1) _)
  obtain ⟨y, hy⟩ := hQ S (NormedSpace.isClosed_invariantSubmodule _) σ hσ_cont
  refine ⟨y.1 + x₀, fun g ↦ ?_⟩
  have hfix := congrArg Subtype.val (hy (QuotientGroup.mk g)); change (σ₀ g y : E) = y.1 at hfix
  rwa [AffineIsometryEquiv.ofLinearCocycle_apply, Submodule.coe_add, subrepresentation_apply,
    ← AffineIsometryEquiv.apply_eq, hρ'_apply, sub_eq_iff_eq_add] at hfix

/-- If `N` is a finite normal subgroup of a topological group `G` and `G ⧸ N` has Banach property
`(F_E)` for all complete uniformly convex spaces `E : Type u`, then so does `G`. -/
theorem hasBanachPropertyF_forall_uniformConvex_of_quotient_finite_normal
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [Finite N]
    (hQ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyF (G ⧸ N) E) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyF G E := fun E _ _ _ _ ↦
  hasBanachPropertyF_of_quotient_finite_normal N fun S hS ↦ by
    have : CompleteSpace S := hS.completeSpace_coe; exact hQ S

omit [TopologicalSpace G] in
/-- For any affine isometric action `ρ` of a perfect group (`commutator G = ⊤`) on a reflexive real
normed space `E`, the translation cocycle takes values in `NormedSpace.complementSubmodule`. -/
theorem cocycle_mem_complementSubmodule_of_commutator_eq_top
    (hG : commutator G = ⊤) (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (g : G) :
    AffineIsometryEquiv.cocycle ρ g ∈
      NormedSpace.complementSubmodule (AffineIsometryEquiv.linearPart ρ) := by
  let π := AffineIsometryEquiv.linearPart ρ; let P := NormedSpace.invariantProj hE π
  let f : G →* Multiplicative E :=
    { toFun := fun x ↦ Multiplicative.ofAdd (P (AffineIsometryEquiv.cocycle ρ x))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [AffineIsometryEquiv.cocycle_mul, map_add,
          NormedSpace.invariantProj_map, add_comm, ofAdd_add] }
  have hP0 : P (AffineIsometryEquiv.cocycle ρ g) = 0 := Multiplicative.ofAdd.injective
    (MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker f (hG.symm ▸ Subgroup.mem_top g)))
  simpa only [P, hP0, sub_zero] using
    NormedSpace.sub_invariantProj_mem_complementSubmodule hE π (AffineIsometryEquiv.cocycle ρ g)

/-- On a reflexive real normed space `E`, a perfect group (`commutator G = ⊤`) has property `(F_E)`
if every strongly continuous affine isometric action whose cocycle lies in the complement submodule
has a bounded cocycle. -/
theorem hasBanachPropertyF_of_commutator_eq_top_of_complement
    (hG : commutator G = ⊤) (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hNoInv : ∀ (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), IsStronglyContinuousAffine ρ →
      (∀ g : G, AffineIsometryEquiv.cocycle ρ g ∈
        NormedSpace.complementSubmodule (AffineIsometryEquiv.linearPart ρ)) →
      Bornology.IsBounded (Set.range (AffineIsometryEquiv.cocycle ρ))) :
    HasBanachPropertyF G E := fun ρ hρ ↦ by
  refine NormedSpace.exists_fixedPoint_of_bounded_orbit_reflexive hE ρ ⟨0, ?_⟩
  simpa only [AffineIsometryEquiv.cocycle_def] using
    hNoInv ρ hρ (cocycle_mem_complementSubmodule_of_commutator_eq_top hG hE ρ)

/-- On a reflexive real normed space `E`, a perfect group (`commutator G = ⊤`) has property `(F_E)`
if every strongly continuous affine isometric action on a closed subspace with no nonzero invariant
vectors has a fixed point. -/
theorem hasBanachPropertyF_of_commutator_eq_top_of_no_invariants
    (hG : commutator G = ⊤) (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hNoInv : ∀ (S : Submodule ℝ E), IsClosed (S : Set E) →
      ∀ (ρ : G →* (S ≃ᵃⁱ[ℝ] S)), IsStronglyContinuousAffine ρ →
        NormedSpace.invariantSubmodule (AffineIsometryEquiv.linearPart ρ) = ⊥ →
        ∃ x : S, ∀ g : G, ρ g x = x) : HasBanachPropertyF G E := fun ρ hρ ↦ by
  let π := AffineIsometryEquiv.linearPart ρ; let S := NormedSpace.complementSubmodule π
  let ρ_S : G →* (S ≃ᵃⁱ[ℝ] S) := AffineIsometryEquiv.ofLinearCocycle (complementRep π)
    (fun g ↦ ⟨AffineIsometryEquiv.cocycle ρ g,
      cocycle_mem_complementSubmodule_of_commutator_eq_top hG hE ρ g⟩) fun g h ↦ Subtype.ext (by
      rw [Submodule.coe_add, complementRep_apply]; exact AffineIsometryEquiv.cocycle_mul ρ g h)
  obtain ⟨x, hx⟩ := hNoInv S (NormedSpace.isClosed_complementSubmodule π) ρ_S
    (isStronglyContinuousAffine_ofLinearCocycle (complementRep π) _ _
      hρ.linearPart.complementRep (hρ.cocycle.subtype_mk _))
    (by rw [AffineIsometryEquiv.linearPart_ofLinearCocycle]
        exact invariantSubmodule_complementRep_eq_bot hE π)
  refine ⟨x.1, fun g ↦ ?_⟩
  have hxg := congrArg Subtype.val (hx g)
  rwa [AffineIsometryEquiv.ofLinearCocycle_apply, Submodule.coe_add, complementRep_apply,
    ← AffineIsometryEquiv.apply_eq] at hxg

/-- A perfect group (`commutator G = ⊤`) has Banach property `(F_E)` for all complete uniformly
convex spaces `E : Type u` if and only if every strongly continuous affine isometric action on a
complete uniformly convex space `E : Type u` with no nonzero invariant vectors admits a fixed point.
-/
theorem hasBanachPropertyF_forall_uniformConvex_iff_no_invariants_of_commutator_eq_top
    (hG : commutator G = ⊤) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyF G E) ↔
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E]
      (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), IsStronglyContinuousAffine ρ →
      NormedSpace.invariantSubmodule (AffineIsometryEquiv.linearPart ρ) = ⊥ →
      ∃ x : E, ∀ g : G, ρ g x = x) := by
  refine ⟨fun hF E _ _ _ _ ρ hρ _ ↦ hF E ρ hρ, fun hNoInv E _ _ _ _ ↦ ?_⟩
  have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  exact hasBanachPropertyF_of_commutator_eq_top_of_no_invariants hG hRefl fun S hS ρ hρ hbot ↦ by
    have : CompleteSpace S := hS.completeSpace_coe; exact hNoInv S ρ hρ hbot

end PropertyF

/-! ### 2. Commuting Subgroups Fixed-Point Lemma -/

section CommutingSubgroups

/-- If `H₁` and `H₂` are commuting subgroups of a topological group `G` acting strongly
continuously by affine isometries on a reflexive real normed space `E`, and the restricted linear
part on `H₁` has no almost invariant vectors, then `H₂` admits a global fixed point in `E`. -/
theorem exists_fixedPoint_right_of_commute_of_not_hasAlmostInvariantVectors
    {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H₁ H₂ : Subgroup G) (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂)
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (hρ : IsStronglyContinuousAffine ρ)
    (hNoAIV : ¬ HasAlmostInvariantVectors ((AffineIsometryEquiv.linearPart ρ).comp H₁.subtype)) :
    ∃ x : E, ∀ h₂ ∈ H₂, ρ h₂ x = x := by
  let π := AffineIsometryEquiv.linearPart ρ; let c := AffineIsometryEquiv.cocycle ρ
  rw [hasAlmostInvariantVectors_iff] at hNoAIV; push Not at hNoAIV
  obtain ⟨K, hK_comp, ε, hε_pos, hK_gap⟩ := hNoAIV
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨0, fun h₂ _ ↦ ?_⟩; by_contra hne
    have hc_ne : c h₂ ≠ 0 := by simpa [c, AffineIsometryEquiv.cocycle_apply] using hne
    exact (hK_gap (‖c h₂‖⁻¹ • c h₂) (by simp [norm_smul, hc_ne])).choose_spec.1
  · obtain ⟨k₀, _, hk₀_max⟩ :=
      hK_comp.exists_isMaxOn hK_ne (hρ.cocycle.comp continuous_subtype_val).norm.continuousOn
    have hbdd_H₂ : Bornology.IsBounded (Set.range fun h₂ : H₂ ↦ (ρ.comp H₂.subtype) h₂ 0) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨(2 * ‖c k₀.1‖) / ε, ?_⟩
      rintro _ ⟨h₂, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only; rw [MonoidHom.comp_apply, Subgroup.coe_subtype,
        ← AffineIsometryEquiv.cocycle_apply ρ h₂.1]
      change ‖c h₂.1‖ ≤ 2 * ‖c k₀.1‖ / ε
      rcases eq_or_ne (c h₂.1) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have hnorm : 0 < ‖c h₂.1‖ := norm_pos_iff.mpr hne
        obtain ⟨k, hkK, hk_ge⟩ := hK_gap (‖c h₂.1‖⁻¹ • c h₂.1) (by simp [norm_smul, hne])
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype, map_smul, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), le_inv_mul_iff₀ hnorm] at hk_ge
        have hcomm_id : π k.1 (c h₂.1) - c h₂.1 = π h₂.1 (c k.1) - c k.1 := by
          have hmul : c (k.1 * h₂.1) = c (h₂.1 * k.1) := by rw [(hcomm k.1 k.2 h₂.1 h₂.2).eq]
          dsimp only [c, π] at hmul ⊢
          rw [AffineIsometryEquiv.cocycle_mul, AffineIsometryEquiv.cocycle_mul] at hmul
          exact sub_eq_sub_iff_add_eq_add.mpr hmul
        refine (le_div_iff₀ hε_pos).mpr (hk_ge.trans (by
          rw [hcomm_id]; have hk0 : ‖c k.1‖ ≤ ‖c k₀.1‖ := hk₀_max hkK
          calc ‖π h₂.1 (c k.1) - c k.1‖ ≤ ‖π h₂.1 (c k.1)‖ + ‖c k.1‖ := norm_sub_le _ _
            _ ≤ 2 * ‖c k₀.1‖ := by rw [(π h₂.1).norm_map]; linarith))
    obtain ⟨x, hx⟩ :=
      NormedSpace.exists_fixedPoint_of_bounded_orbit_reflexive hE (ρ.comp H₂.subtype) ⟨0, hbdd_H₂⟩
    exact ⟨x, fun h₂ hh₂ ↦ hx ⟨h₂, hh₂⟩⟩

end CommutingSubgroups

/-! ### 3. Lattice Inheritance and $2$-Integrability -/

section LatticeInheritance

private lemma mul_singleton_eq {G : Type*} [Group G] (S : Set G) (g : G) :
    S * {g} = (· * g⁻¹) ⁻¹' S := by
  ext x; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_preimage]
  exact ⟨fun ⟨_, hs, _, ht, hst⟩ ↦ by subst ht hst; simpa,
    fun hx ↦ ⟨x * g⁻¹, hx, g, rfl, inv_mul_cancel_right x g⟩⟩

private lemma measurableSet_sdiff_mul_inv {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {Ω : Set G}
    (hΩ : MeasurableSet Ω) (g : G) : MeasurableSet (Ω \ (Ω * {g⁻¹})) := by
  rw [mul_singleton_eq, inv_inv]; exact hΩ.inter ((continuous_mul_const g).measurable hΩ.compl)

/-- Inheritance of Banach property `(F_E)` from a lattice `Γ ≤ G` to the ambient second-countable
locally compact Borel group `G` with left Haar measure `μ`, for any reflexive real normed space
`E`. -/
theorem hasBanachPropertyF_of_lattice
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (Γ : Subgroup G) [hLat : Γ.IsLattice μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hΓ : HasBanachPropertyF Γ E) : HasBanachPropertyF G E := by
  have : DiscreteTopology Γ := hLat.discreteTopology
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : μ.IsMulRightInvariant := Subgroup.IsLattice.isMulRightInvariant Γ μ
  obtain ⟨F, hF_meas, _, hF_disj, _, hF_dom⟩ := Γ.exists_borel_fundamentalDomain_of_discreteTopology
  have hF_vol : μ F = covolume Γ G μ := ((hF_dom μ).covolume_eq_volume μ).symm
  have hF_pos : 0 < μ F := hF_vol ▸ Subgroup.IsLattice.covolume_pos Γ μ (NeZero.ne μ)
  have hF_ne_top : μ F ≠ ⊤ := hF_vol ▸ Subgroup.IsLattice.covolume_ne_top Γ μ
  intro ρ hρ; obtain ⟨x₀, hx₀⟩ := hΓ (ρ.comp Γ.subtype) (hρ.restrict Γ)
  let ρ' := AffineIsometryEquiv.conjAction (AffineIsometryEquiv.constVAdd ℝ E (-x₀)) ρ
  have hρ'_apply : ∀ g v, ρ' g v = ρ g (v + x₀) - x₀ := conjAction_constVAdd_neg_apply ρ x₀
  have hρ'_coc_cont : Continuous (AffineIsometryEquiv.cocycle ρ') := by
    rw [AffineIsometryEquiv.cocycle_def]; simp_rw [hρ'_apply, zero_add]
    exact (hρ x₀).sub continuous_const
  have hρ'_gamma : ∀ γ : Γ, AffineIsometryEquiv.cocycle ρ' γ.1 = 0 := fun γ ↦ by
    rw [AffineIsometryEquiv.cocycle_apply, hρ'_apply, zero_add, sub_eq_zero]; exact hx₀ γ
  let A : ℕ → Set G := fun n ↦ F ∩ {x : G | ‖AffineIsometryEquiv.cocycle ρ' x‖ ≤ (n : ℝ)}
  have hA_union : (⋃ n : ℕ, A n) = F := by
    ext x; simp only [A, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx,
      fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge ‖AffineIsometryEquiv.cocycle ρ' x‖; ⟨n, hx, hn⟩⟩
  have hmono : Monotone A := fun _ _ hmn _ hx ↦
    ⟨hx.1, (Set.mem_ofPred_eq.mp hx.2).trans (Nat.cast_le.mpr hmn)⟩
  obtain ⟨N, hN⟩ := ((hA_union ▸ tendsto_measure_iUnion_atTop hmono).eventually
    (Ioi_mem_nhds (ENNReal.half_lt_self hF_pos.ne' hF_ne_top))).exists
  let S : Set G := A N
  have hS_meas : MeasurableSet S :=
    hF_meas.inter (isClosed_le hρ'_coc_cont.norm continuous_const).measurableSet
  have hbdd : Bornology.IsBounded (Set.range fun g : G ↦ ρ' g 0) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨2 * (N : ℝ), ?_⟩
    rintro _ ⟨g, rfl⟩; dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, ← AffineIsometryEquiv.cocycle_apply ρ' g]
    suffices hmatch : ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, ∃ γ : Γ, (γ : G) * ω₂ = ω₁ * g by
      obtain ⟨ω₁, hω₁, ω₂, hω₂, γ, hrel⟩ := hmatch
      have hsum : AffineIsometryEquiv.linearPart ρ' ω₁ (AffineIsometryEquiv.cocycle ρ' g) +
          AffineIsometryEquiv.cocycle ρ' ω₁ =
          AffineIsometryEquiv.linearPart ρ' γ.1 (AffineIsometryEquiv.cocycle ρ' ω₂) := by
        rw [← AffineIsometryEquiv.cocycle_mul ρ' ω₁ g, ← hrel,
          AffineIsometryEquiv.cocycle_mul, hρ'_gamma γ, add_zero]
      have hle₁ : ‖AffineIsometryEquiv.cocycle ρ' ω₁‖ ≤ (N : ℝ) := Set.mem_ofPred_eq.mp hω₁.2
      have hle₂ : ‖AffineIsometryEquiv.cocycle ρ' ω₂‖ ≤ (N : ℝ) := Set.mem_ofPred_eq.mp hω₂.2
      rw [← (AffineIsometryEquiv.linearPart ρ' ω₁).norm_map (AffineIsometryEquiv.cocycle ρ' g),
        eq_sub_of_add_eq hsum]
      refine (norm_sub_le _ _).trans ?_
      rw [(AffineIsometryEquiv.linearPart ρ' γ.1).norm_map]; linarith
    by_cases hdisj : Disjoint S (S * {g})
    · have hSg_meas : MeasurableSet (S * {g}) := by
        rw [mul_singleton_eq]; exact (continuous_mul_const g⁻¹).measurable hS_meas
      have hU_vol : μ F < μ (S ∪ S * {g}) := by
        rw [measure_union hdisj hSg_meas, mul_singleton_eq, measure_preimage_mul_right μ g⁻¹ S]
        calc μ F = μ F / 2 + μ F / 2 := (ENNReal.add_halves (μ F)).symm
          _ < μ S + μ S := ENNReal.add_lt_add hN hN
      obtain ⟨x, hxU, y, hyU, γ, hγ_ne, hγ_eq⟩ :=
        (hF_dom μ).exists_ne_one_smul_eq (hS_meas.union hSg_meas).nullMeasurableSet hU_vol
      rcases hxU with hxS | hxSg <;> rcases hyU with hyS | hySg
      · exact False.elim ((Set.disjoint_left.mp (hF_disj hγ_ne))
          ⟨x, hxS.1, hγ_eq⟩ (by simpa using hyS.1))
      · rw [mul_singleton_eq, Set.mem_preimage] at hySg
        exact ⟨y * g⁻¹, hySg, x, hxS, γ, by simpa [Subgroup.smul_def, smul_eq_mul] using hγ_eq⟩
      · rw [mul_singleton_eq, Set.mem_preimage] at hxSg
        refine ⟨x * g⁻¹, hxSg, y, hyS, γ⁻¹, ?_⟩
        rw [Subgroup.coe_inv, ← show (γ : G) * x = y from hγ_eq]; group
      · rw [mul_singleton_eq, Set.mem_preimage] at hxSg hySg
        have hz : y * g⁻¹ ∈ γ • F := ⟨x * g⁻¹, hxSg.1, by
          dsimp only; rw [Subgroup.smul_def, smul_eq_mul, ← mul_assoc,
            show (γ : G) * x = y from hγ_eq]⟩
        exact False.elim ((Set.disjoint_left.mp (hF_disj hγ_ne)) hz (by simpa using hySg.1))
    · obtain ⟨y, hyS, hySg⟩ := Set.not_disjoint_iff.mp hdisj
      rw [mul_singleton_eq, Set.mem_preimage] at hySg
      exact ⟨y * g⁻¹, hySg, y, hyS, 1, by simp⟩
  obtain ⟨y, hy⟩ := NormedSpace.exists_fixedPoint_of_bounded_orbit_reflexive hE ρ' ⟨0, hbdd⟩
  exact ⟨y + x₀, fun g ↦ sub_eq_iff_eq_add.mp (by simpa only [hρ'_apply] using hy g)⟩

section FundamentalDomainCocycle

variable {G : Type*} [Group G] {Γ : Subgroup G} {Ω : Set G}

/-- The canonical projection `G → Ω` modulo left `Γ`-translation associated with a strict
fundamental domain `Ω`. -/
noncomputable def fundDomainProj (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (x : G) : G :=
  (hΩ x).choose • x

theorem fundDomainProj_def (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (x : G) :
    fundDomainProj hΩ x = (hΩ x).choose • x := by rfl

theorem fundDomainProj_mem (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (x : G) :
    fundDomainProj hΩ x ∈ Ω := (hΩ x).choose_spec.1

/-- The canonical `Γ`-valued cocycle associated with right multiplication on a strict left
`Γ`-fundamental domain `Ω`, satisfying
`x * g = (fundDomainCocycle hΩ g x : G) * fundDomainProj hΩ (x * g)`. -/
noncomputable def fundDomainCocycle (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g x : G) : Γ :=
  ((hΩ (x * g)).choose)⁻¹

theorem fundDomainCocycle_def (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g x : G) :
    fundDomainCocycle hΩ g x = ((hΩ (x * g)).choose)⁻¹ := by rfl

theorem mul_eq_fundDomainCocycle_mul_proj (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g x : G) :
    x * g = (fundDomainCocycle hΩ g x : G) * fundDomainProj hΩ (x * g) := by
  rw [fundDomainCocycle_def, fundDomainProj_def, Subgroup.smul_def, smul_eq_mul,
    Subgroup.coe_inv, inv_mul_cancel_left]

@[simp] theorem fundDomainProj_one {hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω} {ω : G} (hω : ω ∈ Ω) :
    fundDomainProj hΩ ω = ω := by
  rw [fundDomainProj_def, ((hΩ ω).choose_spec.2 1 (by simpa using hω)).symm, one_smul]

@[simp] theorem fundDomainCocycle_one {hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω} {ω : G} (hω : ω ∈ Ω) :
    fundDomainCocycle hΩ 1 ω = 1 := by
  rw [fundDomainCocycle_def, ((hΩ (ω * 1)).choose_spec.2 1 (by simpa using hω)).symm, inv_one]

theorem fundDomainProj_smul (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (γ : Γ) (x : G) :
    fundDomainProj hΩ (γ • x) = fundDomainProj hΩ x := by
  have hmem : ((hΩ (γ • x)).choose * γ) • x ∈ Ω := by
    rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, mul_assoc]; exact fundDomainProj_mem hΩ _
  rw [fundDomainProj_def, fundDomainProj_def, Subgroup.smul_def, smul_eq_mul,
    Subgroup.smul_def, smul_eq_mul, ← mul_assoc, ← Subgroup.coe_mul,
    (hΩ x).choose_spec.2 _ hmem, Subgroup.smul_def, smul_eq_mul]

theorem fundDomainProj_mul (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g₁ g₂ x : G) :
    fundDomainProj hΩ (x * (g₁ * g₂)) = fundDomainProj hΩ (fundDomainProj hΩ (x * g₁) * g₂) := by
  conv_lhs => rw [← mul_assoc, mul_eq_fundDomainCocycle_mul_proj hΩ g₁ x, mul_assoc]
  simpa [Subgroup.smul_def, smul_eq_mul] using
    fundDomainProj_smul hΩ (fundDomainCocycle hΩ g₁ x) (fundDomainProj hΩ (x * g₁) * g₂)

theorem fundDomainCocycle_mul (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g₁ g₂ x : G) :
    fundDomainCocycle hΩ (g₁ * g₂) x =
      fundDomainCocycle hΩ g₁ x * fundDomainCocycle hΩ g₂ (fundDomainProj hΩ (x * g₁)) := by
  refine Subtype.ext (mul_right_cancel (b := fundDomainProj hΩ (x * (g₁ * g₂))) ?_)
  calc (fundDomainCocycle hΩ (g₁ * g₂) x : G) * fundDomainProj hΩ (x * (g₁ * g₂))
      = (x * g₁) * g₂ := by rw [← mul_eq_fundDomainCocycle_mul_proj, mul_assoc]
    _ = ((fundDomainCocycle hΩ g₁ x * fundDomainCocycle hΩ g₂ (fundDomainProj hΩ (x * g₁)) :
          Γ) : G) * fundDomainProj hΩ (x * (g₁ * g₂)) := by
        conv_lhs => rw [mul_eq_fundDomainCocycle_mul_proj hΩ g₁ x, mul_assoc]
        rw [mul_eq_fundDomainCocycle_mul_proj hΩ g₂ (fundDomainProj hΩ (x * g₁)), ← mul_assoc,
          ← Subgroup.coe_mul, ← fundDomainProj_mul]

end FundamentalDomainCocycle

/-- A lattice `Γ ≤ G` equipped with a Borel strict fundamental domain `Ω ⊆ G` is *2-integrable*
(with respect to complete uniformly convex spaces in universe `u`) if for every complete uniformly
convex space `E : Type u` and every affine isometric action `ρ : Γ →* (E ≃ᵃⁱ[ℝ] E)`, the induced
cocycle `ω ↦ cocycle ρ (fundDomainCocycle hΩ g ω)` defines a continuous map
`G → Lp E 2 (μ.restrict Ω)`. -/
def IsTwoIntegrableLattice {G : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G) (Ω : Set G) : Prop :=
  Γ.IsLattice μ ∧ MeasurableSet Ω ∧
    ∃ hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [CompleteSpace E] [UniformConvexSpace E] (ρ : Γ →* (E ≃ᵃⁱ[ℝ] E)),
        ∃ cLp : G → MeasureTheory.Lp E 2 (μ.restrict Ω), Continuous cLp ∧
          ∀ g : G, (cLp g : G → E) =ᵐ[μ.restrict Ω]
            fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ g ω)

theorem isTwoIntegrableLattice_def {G : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G) (Ω : Set G) : IsTwoIntegrableLattice.{u, v} Γ μ Ω =
      (Γ.IsLattice μ ∧ MeasurableSet Ω ∧ ∃ hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω,
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
          [CompleteSpace E] [UniformConvexSpace E] (ρ : Γ →* (E ≃ᵃⁱ[ℝ] E)),
          ∃ cLp : G → MeasureTheory.Lp E 2 (μ.restrict Ω), Continuous cLp ∧
            ∀ g : G, (cLp g : G → E) =ᵐ[μ.restrict Ω]
              fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ g ω)) := by rfl

@[simp, grind =]
theorem isTwoIntegrableLattice_iff {G : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G) (Ω : Set G) : IsTwoIntegrableLattice.{u, v} Γ μ Ω ↔
      (Γ.IsLattice μ ∧ MeasurableSet Ω ∧ ∃ hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω,
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
          [CompleteSpace E] [UniformConvexSpace E] (ρ : Γ →* (E ≃ᵃⁱ[ℝ] E)),
          ∃ cLp : G → MeasureTheory.Lp E 2 (μ.restrict Ω), Continuous cLp ∧
            ∀ g : G, (cLp g : G → E) =ᵐ[μ.restrict Ω]
              fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ g ω)) := by rfl

private lemma measurableSet_fundDomainCocycle_preimage {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} {Ω : Set G}
    (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g : G) (γ : Γ) :
    MeasurableSet {x : G | fundDomainCocycle hΩ g x = γ} := by
  rw [show {x : G | fundDomainCocycle hΩ g x = γ} = (fun x : G ↦ (γ⁻¹ : G) * (x * g)) ⁻¹' Ω by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, fundDomainCocycle_def]
    exact ⟨fun h ↦ by
      have hch : (hΩ (x * g)).choose = γ⁻¹ := by rw [← h, inv_inv]
      have hmem := fundDomainProj_mem hΩ (x * g)
      rwa [fundDomainProj_def, hch, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv] at hmem,
      fun hx ↦ by rw [((hΩ (x * g)).choose_spec.2 γ⁻¹
        (by simpa [Subgroup.smul_def, smul_eq_mul] using hx)).symm, inv_inv]⟩]
  exact ((continuous_mul_const g).const_mul (γ⁻¹ : G)).measurable hΩ_meas

private lemma measurable_fundDomainProj {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [Countable Γ]
    {Ω : Set G} (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g : G) :
    Measurable (fun x : G ↦ fundDomainProj hΩ (x * g)) := by
  intro U hU
  rw [show (fun x : G ↦ fundDomainProj hΩ (x * g)) ⁻¹' U = ⋃ γ : Γ,
      {x : G | fundDomainCocycle hΩ g x = γ} ∩ ((fun x : G ↦ (γ⁻¹ : G) * (x * g)) ⁻¹' U) by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨fundDomainCocycle hΩ g x, rfl, by
      simpa [fundDomainProj_def, fundDomainCocycle_def, Subgroup.smul_def, smul_eq_mul] using hx⟩,
      fun ⟨γ, hγ, hx⟩ ↦ by
      have hch : (hΩ (x * g)).choose = γ⁻¹ := by rw [← hγ, fundDomainCocycle_def, inv_inv]
      rwa [fundDomainProj_def, hch, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv]⟩]
  exact MeasurableSet.iUnion fun γ ↦ (measurableSet_fundDomainCocycle_preimage hΩ_meas hΩ g γ).inter
    (((continuous_mul_const g).const_mul (γ⁻¹ : G)).measurable hU)

private lemma measurePreserving_fundDomainProj_mul {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {Ω : Set G}
    (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω)
    (hF_dom : IsFundamentalDomain Γ Ω μ) (g : G) :
    MeasurePreserving (fun x : G ↦ fundDomainProj hΩ (x * g)) (μ.restrict Ω) (μ.restrict Ω) := by
  have : MeasurableConstSMul Γ G := ⟨fun γ ↦ (continuous_const_mul (γ : G)).measurable⟩
  have : SMulInvariantMeasure Γ G μ := ⟨fun γ s _ ↦ measure_preimage_mul μ (γ : G) s⟩
  refine ⟨measurable_fundDomainProj hΩ_meas hΩ g, ?_⟩; ext A hA
  rw [Measure.map_apply (measurable_fundDomainProj hΩ_meas hΩ g) hA,
    Measure.restrict_apply ((measurable_fundDomainProj hΩ_meas hΩ g) hA), Measure.restrict_apply hA]
  let B : Set G := A ∩ Ω
  have hpre_eq : (fun x : G ↦ fundDomainProj hΩ (x * g)) ⁻¹' A ∩ Ω =
      ⋃ γ : Γ, (γ • (B * {g⁻¹})) ∩ Ω := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
      Set.mem_smul_set_iff_inv_smul_mem, mul_singleton_eq, inv_inv]
    refine ⟨fun ⟨hωA, hωΩ⟩ ↦ ?_, fun ⟨γ, ⟨hbA, hbΩ⟩, hωΩ⟩ ↦ ?_⟩
    · have hproj_eq : fundDomainProj hΩ (ω * g) = (fundDomainCocycle hΩ g ω)⁻¹ • ω * g := by
        simp [fundDomainProj_def, fundDomainCocycle_def, Subgroup.smul_def, smul_eq_mul, mul_assoc]
      exact ⟨fundDomainCocycle hΩ g ω,
        ⟨hproj_eq ▸ hωA, hproj_eq ▸ fundDomainProj_mem hΩ (ω * g)⟩, hωΩ⟩
    · have huniq : (hΩ (ω * g)).choose = γ⁻¹ := ((hΩ (ω * g)).choose_spec.2 γ⁻¹
        (by simpa [Subgroup.smul_def, smul_eq_mul, mul_assoc] using hbΩ)).symm
      have hproj_eq : fundDomainProj hΩ (ω * g) = γ⁻¹ • ω * g := by
        rw [fundDomainProj_def, huniq, Subgroup.smul_def, smul_eq_mul,
          Subgroup.smul_def, smul_eq_mul, mul_assoc]
      exact ⟨hproj_eq ▸ hbA, hωΩ⟩
  have hBg_meas : MeasurableSet (B * {g⁻¹}) := by
    rw [mul_singleton_eq, inv_inv]; exact (continuous_mul_const g).measurable (hA.inter hΩ_meas)
  have hdisj : Pairwise (Disjoint on fun γ : Γ ↦ (γ • (B * {g⁻¹})) ∩ Ω) := by
    intro γ₁ γ₂ hne; rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨h₁, _⟩ ⟨h₂, _⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, mul_singleton_eq, inv_inv, Set.mem_preimage] at h₁ h₂
    exact hne (inv_injective ((hΩ (ω * g)).unique
      (by simpa [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h₁.2)
      (by simpa [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h₂.2)))
  rw [hpre_eq, measure_iUnion hdisj fun γ ↦ (hBg_meas.const_smul γ).inter hΩ_meas,
    ← hF_dom.measure_eq_tsum (B * {g⁻¹}), mul_singleton_eq, inv_inv,
    measure_preimage_mul_right μ g B]

private lemma stronglyMeasurable_comp_countable_fiber {G E Γ : Type*} [MeasurableSpace G]
    [Countable Γ] [Nonempty Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Γ → (E ≃ᵃⁱ[ℝ] E)) (α : G → Γ) (hα : ∀ γ : Γ, MeasurableSet {ω : G | α ω = γ})
    (β : Γ → G → E) (hβ : ∀ γ : Γ, StronglyMeasurable (β γ)) :
    StronglyMeasurable fun ω : G ↦ φ (α ω) (β (α ω) ω) := by
  classical
  have hfin : ∀ s : Finset Γ,
      StronglyMeasurable fun ω : G ↦ if α ω ∈ s then φ (α ω) (β (α ω) ω) else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using stronglyMeasurable_const
    | @insert γ t hγ ih =>
      have hpart : (fun ω : G ↦ if α ω ∈ insert γ t then φ (α ω) (β (α ω) ω) else 0) =
          fun ω : G ↦ {ω | α ω = γ}.indicator (fun x ↦ φ γ (β γ x)) ω +
            if α ω ∈ t then φ (α ω) (β (α ω) ω) else 0 := funext fun ω ↦ by
        by_cases h1 : α ω = γ <;> simp [Finset.mem_insert, hγ, h1]
      rw [hpart]; exact (((φ γ).continuous.comp_stronglyMeasurable (hβ γ)).indicator (hα γ)).add ih
  obtain ⟨u, hu⟩ := (Set.countable_univ : (Set.univ : Set Γ).Countable).exists_eq_range
    ⟨Classical.arbitrary Γ, trivial⟩
  refine stronglyMeasurable_of_tendsto atTop
    (fun n : ℕ ↦ hfin ((Finset.range (n + 1)).image u)) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨n₀, hn₀⟩ := hu ▸ Set.mem_univ (α ω)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
  exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_image.mpr
    ⟨n₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hn₀⟩))).symm

private lemma tendsto_measure_sdiff_mul_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {Ω : Set G}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : μ Ω < ⊤) :
    Tendsto (fun g : G ↦ μ (Ω \ (Ω * {g⁻¹}))) (𝓝 1) (𝓝 0) := by
  let ind : G → ℝ := Ω.indicator (fun _ ↦ (1 : ℝ))
  have hmem := memLp_indicator_const (p := 1) hΩ_meas.nullMeasurableSet (1 : ℝ) (Or.inr hΩ_fin.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hmem.tendsto_eLpNorm_comp_mul_right_sub_of_regular le_rfl ENNReal.one_ne_top)
    (fun _ ↦ bot_le) fun g ↦ ?_
  calc μ (Ω \ (Ω * {g⁻¹}))
      = ∫⁻ _ in Ω \ (Ω * {g⁻¹}), (1 : ℝ≥0∞) ∂μ :=
        ((setLIntegral_const (Ω \ (Ω * {g⁻¹})) 1).trans (one_mul _)).symm
    _ ≤ ∫⁻ x in Ω \ (Ω * {g⁻¹}), ‖ind (x * g) - ind x‖ₑ ∂μ :=
        setLIntegral_mono' (measurableSet_sdiff_mul_inv hΩ_meas g) fun x hx ↦ by
          have hxgΩ : x * g ∉ Ω := by rw [mul_singleton_eq, inv_inv] at hx; exact hx.2
          simp [ind, Set.indicator_of_mem hx.1, Set.indicator_of_notMem hxgΩ]
    _ ≤ ∫⁻ x, ‖ind (x * g) - ind x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ eLpNorm (fun x ↦ ind (x * g) - ind x) 1 μ := lintegral_eNorm_le_eLpNorm_one

section InducedRep

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {Ω : Set G}
  (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω)
  (hF_dom : IsFundamentalDomain Γ Ω μ) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (π : Γ →* (E ≃ₗᵢ[ℝ] E))

include hΩ_meas hF_dom in
private lemma memLp_inducedLinearShift (g : G) (f : Lp E 2 (μ.restrict Ω)) :
    MemLp (fun ω ↦ π (fundDomainCocycle hΩ g ω) (f (fundDomainProj hΩ (ω * g))))
      2 (μ.restrict Ω) := by
  let f₀ := (Lp.aestronglyMeasurable f).mk f
  have hsm := stronglyMeasurable_comp_countable_fiber (fun γ ↦ (π γ).toAffineIsometryEquiv)
    (fundDomainCocycle hΩ g) (measurableSet_fundDomainCocycle_preimage hΩ_meas hΩ g)
    (fun _ ω ↦ f₀ (fundDomainProj hΩ (ω * g))) fun _ ↦
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.comp_measurable
        (measurable_fundDomainProj hΩ_meas hΩ g)
  have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g
  have hF_aesm : AEStronglyMeasurable
      (fun ω ↦ π (fundDomainCocycle hΩ g ω) (f (fundDomainProj hΩ (ω * g)))) (μ.restrict Ω) :=
    hsm.aestronglyMeasurable.congr
      ((hmp.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable f).ae_eq_mk).symm.mono
        fun ω hω ↦ by dsimp only [Function.comp_def, f₀] at hω ⊢; rw [hω]; rfl)
  refine memLp_iff.mpr ?_
  rw [eLpNorm_congr_norm_ae hF_aesm
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
      (Eventually.of_forall fun ω ↦ by dsimp only [Function.comp_def]; exact (π _).norm_map _),
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp]
  exact (Lp.memLp f).eLpNorm_lt_top

include hΩ_meas hF_dom in
private noncomputable def inducedLinearShift (g : G) :
    Lp E 2 (μ.restrict Ω) →ₗᵢ[ℝ] Lp E 2 (μ.restrict Ω) where
  toFun f := (memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f).toLp _
  map_add' f₁ f₂ := Lp.ext (by
    have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g
    filter_upwards [(memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g (f₁ + f₂)).coeFn_toLp,
      (memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f₁).coeFn_toLp,
      (memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f₂).coeFn_toLp,
      Lp.coeFn_add ((memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f₁).toLp _)
        ((memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f₂).toLp _),
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f₁ f₂)] with ω h1 h2 h3 h4 h5
    dsimp only [Function.comp_def] at h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add])
  map_smul' r f := Lp.ext (by
    have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g
    filter_upwards [(memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g (r • f)).coeFn_toLp,
      (memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f).toLp _),
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul r f)] with ω h1 h2 h3 h4
    dsimp only [Function.comp_def] at h4
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul])
  norm_map' f := by
    have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g
    have hmem := memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f
    change ‖hmem.toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_congr_norm_ae hmem.aestronglyMeasurable
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
        (Eventually.of_forall fun ω ↦ (π _).norm_map _),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp, ← Lp.norm_def]

include hΩ_meas hF_dom in
private lemma coeFn_inducedLinearShift (g : G) (f : Lp E 2 (μ.restrict Ω)) :
    inducedLinearShift μ hΩ_meas hΩ hF_dom π g f =ᵐ[μ.restrict Ω]
      fun ω ↦ π (fundDomainCocycle hΩ g ω) (f (fundDomainProj hΩ (ω * g))) :=
  (memLp_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f).coeFn_toLp

include hΩ_meas hF_dom in
private lemma inducedLinearShift_inv_comp (g : G) (f : Lp E 2 (μ.restrict Ω)) :
    inducedLinearShift μ hΩ_meas hΩ hF_dom π g⁻¹
      (inducedLinearShift μ hΩ_meas hΩ hF_dom π g f) = f := by
  refine Lp.ext ?_
  have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g⁻¹
  filter_upwards [coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g⁻¹ _,
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f),
    ae_restrict_mem hΩ_meas] with ω h1 h2 hωΩ
  dsimp only [Function.comp_def] at h2; rw [h1, h2]
  change (π (fundDomainCocycle hΩ g⁻¹ ω) *
      π (fundDomainCocycle hΩ g (fundDomainProj hΩ (ω * g⁻¹))))
    (f (fundDomainProj hΩ (fundDomainProj hΩ (ω * g⁻¹) * g))) = f ω
  rw [← fundDomainProj_mul hΩ g⁻¹ g ω, inv_mul_cancel, mul_one, fundDomainProj_one hωΩ, ← map_mul,
    ← fundDomainCocycle_mul hΩ g⁻¹ g ω, inv_mul_cancel, fundDomainCocycle_one hωΩ, map_one]; rfl

include hΩ_meas hF_dom in
private noncomputable def inducedLinearRep :
    G →* (Lp E 2 (μ.restrict Ω) ≃ₗᵢ[ℝ] Lp E 2 (μ.restrict Ω)) where
  toFun g :=
    { toFun := inducedLinearShift μ hΩ_meas hΩ hF_dom π g
      invFun := inducedLinearShift μ hΩ_meas hΩ hF_dom π g⁻¹
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := inducedLinearShift_inv_comp μ hΩ_meas hΩ hF_dom π g
      right_inv := fun f ↦ by
        simpa only [inv_inv] using inducedLinearShift_inv_comp μ hΩ_meas hΩ hF_dom π g⁻¹ f
      norm_map' := (inducedLinearShift μ hΩ_meas hΩ hF_dom π g).norm_map }
  map_one' := LinearIsometryEquiv.ext fun f ↦ Lp.ext (by
    filter_upwards [coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π 1 f,
      ae_restrict_mem hΩ_meas] with ω h1 hωΩ
    change (inducedLinearShift μ hΩ_meas hΩ hF_dom π 1 f : G → E) ω = (f : G → E) ω
    rw [h1]; simp [fundDomainCocycle_one hωΩ, fundDomainProj_one hωΩ])
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun f ↦ Lp.ext (by
    have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g₁
    filter_upwards [coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π (g₁ * g₂) f,
      coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g₁ _,
      hmp.quasiMeasurePreserving.ae_eq_comp
        (coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g₂ f)] with ω h1 h2 h3
    dsimp only [Function.comp_def] at h3
    change (inducedLinearShift μ hΩ_meas hΩ hF_dom π (g₁ * g₂) f : G → E) ω =
      (inducedLinearShift μ hΩ_meas hΩ hF_dom π g₁
        (inducedLinearShift μ hΩ_meas hΩ hF_dom π g₂ f) : G → E) ω
    rw [h1, h2, h3, fundDomainProj_mul, fundDomainCocycle_mul, map_mul]; rfl)

end InducedRep

private lemma isStronglyContinuous_inducedLinearRep_bcf {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Γ : Subgroup G} [Countable Γ] {Ω : Set G} (hΩ_meas : MeasurableSet Ω)
    (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (hF_dom : IsFundamentalDomain Γ Ω μ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (π : Γ →* (E ≃ₗᵢ[ℝ] E))
    [IsFiniteMeasure (μ.restrict Ω)] (b : BoundedContinuousFunction G E) :
    Tendsto (fun g : G ↦ inducedLinearRep μ hΩ_meas hΩ hF_dom π g
      (BoundedContinuousFunction.toLp 2 (μ.restrict Ω) ℝ b))
      (𝓝 1) (𝓝 (BoundedContinuousFunction.toLp 2 (μ.restrict Ω) ℝ b)) := by
  let πG := inducedLinearRep μ hΩ_meas hΩ hF_dom π
  have hΩ_fin : μ Ω < ⊤ := by simpa using measure_lt_top (μ.restrict Ω) Set.univ
  obtain ⟨M, hM⟩ := b.isBounded_range.subset_closedBall (0 : E)
  have hb_le : ∀ x : G, ‖b x‖ ≤ M := fun x ↦ by simpa using hM (Set.mem_range_self x)
  have hbdd_sub : ∀ x y : G, ‖b x - b y‖ ^ 2 ≤ (2 * M) ^ 2 := fun x y ↦ pow_le_pow_left₀
    (norm_nonneg _) (((norm_sub_le _ _).trans (add_le_add (hb_le x) (hb_le y))).trans_eq
      (two_mul M).symm) 2
  let f := BoundedContinuousFunction.toLp 2 (μ.restrict Ω) ℝ b
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun g ↦ ∫ ω, ‖b (ω * g) - b ω‖ ^ 2 ∂(μ.restrict Ω)) (𝓝 1) (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]; intro u hu
    rw [← show ∫ ω, (0 : ℝ) ∂(μ.restrict Ω) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ 2)
      (fun n ↦ (((b.continuous.comp (continuous_mul_const (u n))).sub
        b.continuous).norm.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbdd_sub (ω * u n) ω)
      (Eventually.of_forall fun ω ↦ by
        simpa using ((((b.continuous.tendsto ω).comp (by
          simpa using (tendsto_const_nhds (x := ω)).mul hu)).sub
          (tendsto_const_nhds (x := b ω))).norm.pow 2))
  have hdiff_tend :
      Tendsto (fun g : G ↦ (2 * M) ^ 2 * (μ (Ω \ (Ω * {g⁻¹}))).toReal) (𝓝 1) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal (by norm_num)).comp
      (tendsto_measure_sdiff_mul_inv μ hΩ_meas hΩ_fin)).const_mul ((2 * M) ^ 2)
  have hnorm_sq : Tendsto (fun g : G ↦ ‖πG g f - f‖ ^ 2) (𝓝 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hsq_tend.add hdiff_tend) (fun _ ↦ sq_nonneg _) fun g ↦ ?_
    have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have heq_ae : (fun ω ↦ ‖(πG g f - f) ω‖ ^ 2) =ᵐ[μ.restrict Ω]
        fun ω ↦ ‖π (fundDomainCocycle hΩ g ω) (b (fundDomainProj hΩ (ω * g))) - b ω‖ ^ 2 := by
      have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g
      filter_upwards [Lp.coeFn_sub (πG g f) f, coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f,
        hmp.quasiMeasurePreserving.ae_eq_comp
          (BoundedContinuousFunction.coeFn_toLp 2 (μ.restrict Ω) ℝ b),
        BoundedContinuousFunction.coeFn_toLp 2 (μ.restrict Ω) ℝ b] with ω h1 h2 h3 h4
      have h2' : (πG g f : G → E) ω =
          π (fundDomainCocycle hΩ g ω) (f (fundDomainProj hΩ (ω * g))) := h2
      dsimp only [Function.comp_def] at h3; dsimp only [f] at h2' h4
      rw [h1, Pi.sub_apply, h2', h3, h4]
    rw [show ‖πG g f - f‖ ^ 2 = ∫ ω, ‖(πG g f - f) ω‖ ^ 2 ∂(μ.restrict Ω) by
      simpa only [h2eq, Real.rpow_two] using
        (Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) (πG g f - f)).symm,
      integral_congr_ae heq_ae]
    have hm1 : Integrable (fun ω ↦
        ‖π (fundDomainCocycle hΩ g ω) (b (fundDomainProj hΩ (ω * g))) - b ω‖ ^ 2)
        (μ.restrict Ω) := by
      rw [← integrable_congr heq_ae]; simpa only [h2eq, Real.rpow_two] using
        (Lp.memLp (πG g f - f)).integrable_norm_rpow (by norm_num) (by norm_num)
    have hmeas_diff := measurableSet_sdiff_mul_inv hΩ_meas g
    have hm2a : Integrable (fun ω ↦ ‖b (ω * g) - b ω‖ ^ 2) (μ.restrict Ω) :=
      Integrable.of_bound (((b.continuous.comp (continuous_mul_const g)).sub
        b.continuous).norm.pow 2).aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall
          fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbdd_sub (ω * g) ω)
    let g2 : G → ℝ := (Ω \ (Ω * {g⁻¹})).indicator (fun _ ↦ (2 * M) ^ 2)
    have hm2b : Integrable g2 (μ.restrict Ω) := (integrable_const _).indicator hmeas_diff
    refine (integral_mono_ae hm1 (hm2a.add hm2b) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hΩ_meas] with ω hωΩ
      by_cases hmem : ω ∈ Ω * {g⁻¹}
      · rw [mul_singleton_eq, inv_inv, Set.mem_preimage] at hmem
        have hch : (hΩ (ω * g)).choose = 1 :=
          ((hΩ (ω * g)).choose_spec.2 1 (by simpa using hmem)).symm
        rw [show fundDomainCocycle hΩ g ω = 1 by rw [fundDomainCocycle_def, hch, inv_one],
          show fundDomainProj hΩ (ω * g) = ω * g by rw [fundDomainProj_def, hch, one_smul],
          map_one, LinearIsometryEquiv.coe_one, id_eq]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
      · have hbound : ‖π (fundDomainCocycle hΩ g ω) (b (fundDomainProj hΩ (ω * g))) - b ω‖ ^ 2 ≤
            (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
          rw [(π _).norm_map]; exact (add_le_add (hb_le _) (hb_le _)).trans_eq (two_mul M).symm)) 2
        dsimp only [Pi.add_apply, g2]
        rw [Set.indicator_of_mem (⟨hωΩ, hmem⟩ : ω ∈ Ω \ (Ω * {g⁻¹}))]
        exact hbound.trans (le_add_of_nonneg_left (sq_nonneg _))
    · have hint_add : ∫ ω, ((fun ω ↦ ‖b (ω * g) - b ω‖ ^ 2) + g2) ω ∂(μ.restrict Ω) =
          (∫ ω, ‖b (ω * g) - b ω‖ ^ 2 ∂(μ.restrict Ω)) + ∫ ω, g2 ω ∂(μ.restrict Ω) :=
        integral_add hm2a hm2b
      rw [hint_add]; refine add_le_add le_rfl ?_
      dsimp only [g2]; rw [integral_indicator hmeas_diff, setIntegral_const, smul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Measure.real, Measure.restrict_apply hmeas_diff]
      exact ENNReal.toReal_mono ((measure_mono Set.sdiff_subset).trans_lt hΩ_fin).ne
        (measure_mono Set.inter_subset_left)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq

private lemma isStronglyContinuous_inducedLinearRep {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Γ : Subgroup G} [Countable Γ] {Ω : Set G} (hΩ_meas : MeasurableSet Ω)
    (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (hF_dom : IsFundamentalDomain Γ Ω μ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (hΩ_fin : μ Ω < ⊤) :
    IsStronglyContinuous (inducedLinearRep μ hΩ_meas hΩ hF_dom π) := by
  let πG := inducedLinearRep μ hΩ_meas hΩ hF_dom π
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_fin⟩
  have htend_one : ∀ f : Lp E 2 (μ.restrict Ω), Tendsto (fun g : G ↦ πG g f) (𝓝 1) (𝓝 f) := by
    intro f; rw [Metric.tendsto_nhds]; intro ε hε
    have hdense :=
      BoundedContinuousFunction.toLp_denseRange E (μ.restrict Ω) ℝ (p := 2) (by norm_num)
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ :=
      Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ f) (ε / 3) (by positivity)
    let f₀ := BoundedContinuousFunction.toLp 2 (μ.restrict Ω) ℝ b
    filter_upwards [(Metric.tendsto_nhds.mp (isStronglyContinuous_inducedLinearRep_bcf
      μ hΩ_meas hΩ hF_dom π b)) (ε / 3) (by positivity)] with g hg
    rw [dist_eq_norm] at hb hg ⊢
    have h1 : ‖πG g f - πG g f₀‖ = ‖f - f₀‖ := by rw [← map_sub, (πG g).norm_map]
    calc ‖πG g f - f‖ = ‖(πG g f - πG g f₀) + (πG g f₀ - f₀) + (f₀ - f)‖ := by abel_nf
      _ ≤ (‖πG g f - πG g f₀‖ + ‖πG g f₀ - f₀‖) + ‖f₀ - f‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [h1]; linarith [norm_sub_rev f₀ f]
      _ = ε := by ring
  rw [isStronglyContinuous_iff]; intro f; rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(by simpa using (continuous_const_mul g₀⁻¹).tendsto g₀ :
      Tendsto (fun g : G ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1)).eventually
    (Metric.tendsto_nhds.mp (htend_one f) ε hε)] with g hg
  rw [dist_eq_norm] at hg ⊢
  have hsub : πG g₀ (πG (g₀⁻¹ * g) f - f) = πG g f - πG g₀ f := by
    rw [map_sub]; change (πG g₀ * πG (g₀⁻¹ * g)) f - πG g₀ f = _
    rw [← map_mul, mul_inv_cancel_left]
  rwa [← hsub, (πG g₀).norm_map]

private lemma exists_ae_eq_const_of_right_invariant {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [NormedAddCommGroup E] {Ftilde : G → E} (hFtilde_aesm : AEStronglyMeasurable Ftilde μ)
    (hFtilde_right : ∀ g : G, ∀ᵐ x ∂μ, Ftilde (x * g) = Ftilde x) :
    ∃ x₀ : E, ∀ᵐ y ∂μ, Ftilde y = x₀ := by
  let F₀ := hFtilde_aesm.mk Ftilde; have hF₀_ae := hFtilde_aesm.ae_eq_mk
  let S_prod : Set (G × G) := {z : G × G | F₀ (z.1 * z.2) ≠ F₀ z.1}
  have hS_meas : MeasurableSet S_prod := by
    rw [show S_prod = (fun z : G × G ↦ ‖F₀ (z.1 * z.2) - F₀ z.1‖) ⁻¹' {0}ᶜ by
      ext z; simp [S_prod, sub_eq_zero]]
    exact ((hFtilde_aesm.stronglyMeasurable_mk.comp_measurable measurable_mul).sub
      (hFtilde_aesm.stronglyMeasurable_mk.comp_measurable measurable_fst)).norm.measurable
      (measurableSet_singleton 0).compl
  have hS_null : (μ.prod μ) S_prod = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hS_meas).aemeasurable).mpr
      (Eventually.of_forall fun g ↦ ?_)
    have hF₀_g : ∀ᵐ x ∂μ, F₀ (x * g) = F₀ x := by
      filter_upwards [hF₀_ae, (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae hF₀_ae,
        hFtilde_right g] with x h1 h2 h3
      have h1' : Ftilde x = F₀ x := h1; have h2' : Ftilde (x * g) = F₀ (x * g) := h2
      rw [← h2', ← h1', h3]
    simpa [S_prod, ae_iff] using hF₀_g
  let T_prod : Set (G × G) := {z : G × G | F₀ z.2 ≠ F₀ z.1}
  have hT_pre : T_prod = (fun z : G × G ↦ (z.1, z.1⁻¹ * z.2)) ⁻¹' S_prod := by
    ext z; simp [T_prod, S_prod]
  have hT_meas : MeasurableSet T_prod :=
    hT_pre ▸ (measurable_fst.prodMk (measurable_fst.inv.mul measurable_snd)) hS_meas
  have hT_null : (μ.prod μ) T_prod = 0 := by
    rw [hT_pre, (measurePreserving_prod_inv_mul μ μ).measure_preimage hS_meas.nullMeasurableSet]
    exact hS_null
  rw [Measure.prod_apply hT_meas] at hT_null
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨x₀, hx₀⟩ := (by
    filter_upwards [(lintegral_eq_zero_iff'
      (measurable_measure_prodMk_left hT_meas).aemeasurable).mp hT_null] with x hx
    simpa [T_prod, ae_iff] using hx : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, F₀ y = F₀ x).exists
  exact ⟨F₀ x₀, hF₀_ae.trans hx₀⟩

private lemma ae_of_fundDomain_cover {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    {Γ : Subgroup G} [Countable Γ] {Ω : Set G} (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω)
    (P : G → Prop) (hP : ∀ γ : Γ, ∀ᵐ x ∂μ, x ∈ γ • Ω → P x) : ∀ᵐ x ∂μ, P x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ Set.mem_iUnion.mpr ⟨((hΩ x).choose)⁻¹, ?_⟩)
    (measure_iUnion_null fun γ ↦ by simpa [ae_iff, not_imp] using hP γ)
  refine ⟨Set.mem_smul_set_iff_inv_smul_mem.mpr ?_, hx⟩
  rw [inv_inv, ← fundDomainProj_def]; exact fundDomainProj_mem hΩ x

/-- Inheritance of Banach property `(F_E)` from a second-countable locally compact Hausdorff Borel
group `G` with left Haar measure `μ` to a 2-integrable lattice `Γ ≤ G` with Borel fundamental
domain `Ω`, assuming `G` has Banach property `(F_{L²(Ω; E)})`. -/
theorem hasBanachPropertyF_lattice_of_isTwoIntegrable
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (Γ : Subgroup G) (Ω : Set G) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] (hInt : IsTwoIntegrableLattice.{u, v} Γ μ Ω)
    (hG : HasBanachPropertyF G (MeasureTheory.Lp E 2 (μ.restrict Ω))) : HasBanachPropertyF Γ E := by
  obtain ⟨hLat, hΩ_meas, hΩ, hInt_coc⟩ := hInt
  have : DiscreteTopology Γ := hLat.discreteTopology
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : μ.IsMulRightInvariant := Subgroup.IsLattice.isMulRightInvariant Γ μ
  have hF_dom : IsFundamentalDomain Γ Ω μ := IsFundamentalDomain.mk' hΩ_meas.nullMeasurableSet hΩ
  have hΩ_fin : μ Ω < ⊤ := (hF_dom.covolume_eq_volume μ).symm ▸ hLat.covolume_lt_top
  intro ρ _; let π := AffineIsometryEquiv.linearPart ρ; let c := AffineIsometryEquiv.cocycle ρ
  obtain ⟨cLp, hcLp_cont, hcLp_ae⟩ := hInt_coc E ρ
  let πG := inducedLinearRep μ hΩ_meas hΩ hF_dom π
  let R := AffineIsometryEquiv.ofLinearCocycle πG cLp fun g₁ g₂ ↦ Lp.ext (by
    have hmp := measurePreserving_fundDomainProj_mul μ hΩ_meas hΩ hF_dom g₁
    filter_upwards [hcLp_ae (g₁ * g₂), Lp.coeFn_add (πG g₁ (cLp g₂)) (cLp g₁),
      coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g₁ (cLp g₂),
      hmp.quasiMeasurePreserving.ae_eq_comp (hcLp_ae g₂), hcLp_ae g₁] with ω h1 h2 h3 h4 h5
    dsimp only [Function.comp_def] at h4; rw [h1, h2, Pi.add_apply]
    change _ = (inducedLinearShift μ hΩ_meas hΩ hF_dom π g₁ (cLp g₂) : G → E) ω + cLp g₁ ω
    rw [h3, h5, show cLp g₂ (fundDomainProj hΩ (ω * g₁)) =
      c (fundDomainCocycle hΩ g₂ (fundDomainProj hΩ (ω * g₁))) from h4,
      fundDomainCocycle_mul, AffineIsometryEquiv.cocycle_mul])
  obtain ⟨f₀, hf₀⟩ := hG R (isStronglyContinuousAffine_ofLinearCocycle πG cLp _
    (isStronglyContinuous_inducedLinearRep μ hΩ_meas hΩ hF_dom π hΩ_fin) hcLp_cont)
  let Ftilde : G → E := fun x ↦ ρ ((hΩ x).choose)⁻¹ (f₀ (fundDomainProj hΩ x))
  have hFtilde_gamma : ∀ (γ : Γ) (x : G), Ftilde (γ.1 * x) = ρ γ (Ftilde x) := fun γ x ↦ by
    have hmem : ((hΩ (γ.1 * x)).choose * γ) • x ∈ Ω := by
      rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, mul_assoc]
      exact fundDomainProj_mem hΩ _
    have hinv : ((hΩ (γ.1 * x)).choose)⁻¹ = γ * ((hΩ x).choose)⁻¹ := by
      rw [← mul_inv_eq_iff_eq_mul, ((hΩ x).choose_spec.2 _ hmem).symm]; group
    dsimp only [Ftilde]
    rw [hinv, show fundDomainProj hΩ (γ.1 * x) = fundDomainProj hΩ x by
      simpa only [Subgroup.smul_def, smul_eq_mul] using fundDomainProj_smul hΩ γ x, map_mul]; rfl
  have hFtilde_right_ae : ∀ g : G, ∀ᵐ x ∂μ, Ftilde (x * g) = Ftilde x := fun g ↦ by
    have hfix_ae : ∀ᵐ ω ∂(μ.restrict Ω),
        ρ (fundDomainCocycle hΩ g ω) (f₀ (fundDomainProj hΩ (ω * g))) = f₀ ω := by
      have hfg := hf₀ g; rw [AffineIsometryEquiv.ofLinearCocycle_apply] at hfg
      filter_upwards [Lp.ext_iff.mp hfg, Lp.coeFn_add (πG g f₀) (cLp g),
        coeFn_inducedLinearShift μ hΩ_meas hΩ hF_dom π g f₀, hcLp_ae g] with ω h1 h2 h3 h4
      have h5 : (πG g f₀ + cLp g) ω = f₀ ω := h1; rw [h2, Pi.add_apply] at h5
      change (inducedLinearShift μ hΩ_meas hΩ hF_dom π g f₀ : G → E) ω + cLp g ω = f₀ ω at h5
      rwa [h3, h4, ← AffineIsometryEquiv.apply_eq] at h5
    refine ae_of_fundDomain_cover μ hΩ _ fun γ ↦ ?_
    filter_upwards [(measurePreserving_smul γ⁻¹ μ).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩ_meas).mp hfix_ae)] with x hx hmem
    have hωΩ : γ⁻¹ • x ∈ Ω := Set.mem_smul_set_iff_inv_smul_mem.mp hmem
    rw [show x = γ.1 * (γ⁻¹ • x) by
        rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv, mul_inv_cancel_left],
      mul_assoc, hFtilde_gamma γ ((γ⁻¹ • x) * g), hFtilde_gamma γ (γ⁻¹ • x)]
    have hch : (hΩ (γ⁻¹ • x)).choose = 1 :=
      ((hΩ (γ⁻¹ • x)).choose_spec.2 1 (by simpa using hωΩ)).symm
    have hF1 : Ftilde (γ⁻¹ • x) = f₀ (γ⁻¹ • x) := by
      dsimp only [Ftilde]; rw [fundDomainProj_one hωΩ, hch, inv_one, map_one]; rfl
    rw [hF1]; exact congrArg (ρ γ) (hx hωΩ)
  have hFtilde_aesm : AEStronglyMeasurable Ftilde μ := by
    let g₀ := (Lp.aestronglyMeasurable f₀).mk f₀
    let Gtilde : G → E := fun x ↦ ρ ((hΩ x).choose)⁻¹ (g₀ (fundDomainProj hΩ x))
    have hch_meas : ∀ γ : Γ, MeasurableSet {x : G | (hΩ x).choose = γ} := fun γ ↦ by
      rw [show {x : G | (hΩ x).choose = γ} = (fun x : G ↦ γ.1 * x) ⁻¹' Ω by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun h ↦ by
          have hmem := fundDomainProj_mem hΩ x
          rwa [fundDomainProj_def, h, Subgroup.smul_def, smul_eq_mul] at hmem,
          fun hx ↦ ((hΩ x).choose_spec.2 γ
            (by simpa [Subgroup.smul_def, smul_eq_mul] using hx)).symm⟩]
      exact (continuous_const_mul γ.1).measurable hΩ_meas
    have hGtilde_sm : StronglyMeasurable Gtilde := by
      rw [show Gtilde = fun x ↦ ρ ((hΩ x).choose)⁻¹ (g₀ (((hΩ x).choose : G) * x)) from
        funext fun x ↦ by simp [Gtilde, fundDomainProj_def, Subgroup.smul_def, smul_eq_mul]]
      exact stronglyMeasurable_comp_countable_fiber (fun γ : Γ ↦ ρ γ⁻¹) (fun x ↦ (hΩ x).choose)
        hch_meas (fun γ x ↦ g₀ (γ.1 * x)) fun γ ↦
          (Lp.aestronglyMeasurable f₀).stronglyMeasurable_mk.comp_measurable
            (continuous_const_mul γ.1).measurable
    refine hGtilde_sm.aestronglyMeasurable.congr (ae_of_fundDomain_cover μ hΩ _ fun γ ↦ ?_)
    filter_upwards [(measurePreserving_smul γ⁻¹ μ).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩ_meas).mp (Lp.aestronglyMeasurable f₀).ae_eq_mk.symm)] with x hx hmem
    have hωΩ : γ⁻¹ • x ∈ Ω := Set.mem_smul_set_iff_inv_smul_mem.mp hmem
    have hproj : fundDomainProj hΩ x = γ⁻¹ • x := by
      rw [fundDomainProj_def, ((hΩ x).choose_spec.2 γ⁻¹ hωΩ).symm]
    dsimp only [Gtilde, Ftilde]; rw [hproj]; exact congrArg _ (hx hωΩ)
  obtain ⟨x₀, hFtilde_const⟩ :=
    exists_ae_eq_const_of_right_invariant μ hFtilde_aesm hFtilde_right_ae
  refine ⟨x₀, fun γ ↦ ?_⟩
  obtain ⟨y, hy1, hy2⟩ := (hFtilde_const.and
    ((measurePreserving_mul_left μ γ.1).quasiMeasurePreserving.ae hFtilde_const)).exists
  rw [← hy1, ← hFtilde_gamma γ y, hy2, hy1]

/-- If `G` is a second-countable locally compact Hausdorff Borel group with left Haar measure `μ`,
`Γ ≤ G` is a 2-integrable lattice with Borel fundamental domain `Ω`, and `G` has Banach property
`(F_F)` for all complete uniformly convex spaces `F`, then `Γ` has Banach property `(F_E)` for all
complete uniformly convex spaces `E`. -/
theorem hasBanachPropertyF_lattice_forall_uniformConvex_of_isTwoIntegrable
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (Γ : Subgroup G) (Ω : Set G) (hInt : IsTwoIntegrableLattice.{u, v} Γ μ Ω)
    (hG : ∀ (F : Type (max v u)) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [UniformConvexSpace F], HasBanachPropertyF G F) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyF Γ E := by
  intro E _ _ _ _
  have : UniformConvexSpace (MeasureTheory.Lp E 2 (μ.restrict Ω)) :=
    NormedSpace.uniformConvexSpace_Lp_two_of_hasModulusOfConvexityLowerBound
      (fun ε hε _ ↦ TauCeti.modulusOfConvexity_pos E hε) (μ.restrict Ω)
      (NormedSpace.hasModulusOfConvexityLowerBound_modulusOfConvexity E)
  exact hasBanachPropertyF_lattice_of_isTwoIntegrable μ Γ Ω hInt (hG _)

end LatticeInheritance

/-! ### 4. Reflexive Howe--Moore and Metric Mautner Properties -/

section HoweMooreAndMautner

/-- A topological group `G` has the *reflexive Howe--Moore property* (with respect to complete
reflexive spaces in universe `u`) if for every strongly continuous linear isometric representation
`π : G →* (E ≃ₗᵢ[ℝ] E)` on a reflexive real Banach space `E : Type u` with
`NormedSpace.invariantSubmodule π = ⊥`, all matrix coefficients `g ↦ φ (π g v)` vanish at
`Filter.cocompact G`. -/
def HasReflexiveHoweMooreProperty (G : Type v) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
    ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π →
      NormedSpace.invariantSubmodule π = ⊥ →
      ∀ (v : E) (φ : StrongDual ℝ E), Tendsto (fun g : G ↦ φ (π g v)) (cocompact G) (𝓝 0)

theorem hasReflexiveHoweMooreProperty_def (G : Type v) [Group G] [TopologicalSpace G] :
    HasReflexiveHoweMooreProperty.{u, v} G =
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        Surjective (NormedSpace.inclusionInDoubleDual ℝ E) → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)),
        IsStronglyContinuous π → NormedSpace.invariantSubmodule π = ⊥ →
        ∀ (v : E) (φ : StrongDual ℝ E),
          Tendsto (fun g : G ↦ φ (π g v)) (cocompact G) (𝓝 0) := by rfl

@[simp, grind =]
theorem hasReflexiveHoweMooreProperty_iff (G : Type v) [Group G] [TopologicalSpace G] :
    HasReflexiveHoweMooreProperty.{u, v} G ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        Surjective (NormedSpace.inclusionInDoubleDual ℝ E) → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)),
        IsStronglyContinuous π → NormedSpace.invariantSubmodule π = ⊥ →
        ∀ (v : E) (φ : StrongDual ℝ E),
          Tendsto (fun g : G ↦ φ (π g v)) (cocompact G) (𝓝 0) := by rfl

private lemma exists_not_mem_of_not_isCompact_closure {G : Type*} [TopologicalSpace G] [T2Space G]
    {S : Set G} (hS : ¬ IsCompact (closure S)) {K : Set G} (hK : IsCompact K) :
    ∃ x ∈ S, x ∉ K := by
  by_contra h; push Not at h
  exact hS (hK.of_isClosed_subset isClosed_closure (closure_minimal h hK.isClosed))

/-- If a Hausdorff group `G` has the reflexive Howe--Moore property and `H ≤ G` is non-relatively
compact, then `H` and `G` have the same invariant vectors in every strongly continuous linear
isometric representation on a reflexive real normed space `E : Type u`. -/
theorem HasReflexiveHoweMooreProperty.invariantSubmodule_eq_of_not_isCompact_closure
    {G : Type v} [Group G] [TopologicalSpace G] [T2Space G]
    (hHM : HasReflexiveHoweMooreProperty.{u, v} G) {H : Subgroup G}
    (hH : ¬ IsCompact (closure (H : Set G)))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {π : G →* (E ≃ₗᵢ[ℝ] E)} (hπ : IsStronglyContinuous π) :
    NormedSpace.invariantSubmodule (π.comp H.subtype) = NormedSpace.invariantSubmodule π := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  refine le_antisymm ?_ fun v hv ↦ (NormedSpace.mem_invariantSubmodule_iff _).mpr fun h ↦
    (NormedSpace.mem_invariantSubmodule_iff _).mp hv h.1
  intro v hv; let S := NormedSpace.complementSubmodule π; let P := NormedSpace.invariantProj hE π
  have hv₁_inv := NormedSpace.invariantProj_mem_invariantSubmodule hE π v
  have hv₂_H : v - P v ∈ NormedSpace.invariantSubmodule (π.comp H.subtype) :=
    (NormedSpace.invariantSubmodule (π.comp H.subtype)).sub_mem hv
      ((NormedSpace.mem_invariantSubmodule_iff (π.comp H.subtype)).mpr fun h ↦
        (NormedSpace.mem_invariantSubmodule_iff π).mp hv₁_inv h.1)
  have hS_refl := S.surjective_inclusionInDoubleDual (NormedSpace.isClosed_complementSubmodule π) hE
  have hS_comp : CompleteSpace S := (NormedSpace.isClosed_complementSubmodule π).completeSpace_coe
  let w : S := ⟨v - P v, NormedSpace.sub_invariantProj_mem_complementSubmodule hE π v⟩
  have hw_zero : w = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
    have htend := hHM S hS_refl (complementRep π) hπ.complementRep
      (invariantSubmodule_complementRep_eq_bot hE π) w φ
    rw [← abs_eq_zero]; refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.mp ((Metric.tendsto_nhds.mp htend) ε hε)
    obtain ⟨h, hhH, hhK⟩ := exists_not_mem_of_not_isCompact_closure hH hK_comp
    have hfix : complementRep π h w = w := Subtype.ext (by
      rw [complementRep_apply]; exact (NormedSpace.mem_invariantSubmodule_iff _).mp hv₂_H ⟨h, hhH⟩)
    have hlt := hK hhK; change dist (φ (complementRep π h w)) 0 < ε at hlt
    rw [hfix, Real.dist_eq, sub_zero] at hlt; linarith
  exact (sub_eq_zero.mp (congrArg Subtype.val hw_zero)) ▸ hv₁_inv

/-- Under the reflexive Howe--Moore property, a non-relatively compact subgroup `H ≤ G` has the
same complement submodule as `G` for every strongly continuous linear isometric representation on a
reflexive real normed space `E : Type u`. -/
theorem HasReflexiveHoweMooreProperty.complementSubmodule_eq_of_not_isCompact_closure
    {G : Type v} [Group G] [TopologicalSpace G] [T2Space G]
    (hHM : HasReflexiveHoweMooreProperty.{u, v} G) {H : Subgroup G}
    (hH : ¬ IsCompact (closure (H : Set G)))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {π : G →* (E ≃ₗᵢ[ℝ] E)} (hπ : IsStronglyContinuous π) :
    NormedSpace.complementSubmodule (π.comp H.subtype) = NormedSpace.complementSubmodule π := by
  have hcompl_le :
      NormedSpace.complementSubmodule (π.comp H.subtype) ≤ NormedSpace.complementSubmodule π := by
    rw [NormedSpace.complementSubmodule_eq_closure_span_sub,
      NormedSpace.complementSubmodule_eq_closure_span_sub]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]; rintro _ ⟨h, w, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h.1, w, rfl⟩)
  refine le_antisymm hcompl_le fun v hv ↦ ?_
  let P_H := NormedSpace.invariantProj hE (π.comp H.subtype)
  have hv₁_inv : P_H v ∈ NormedSpace.invariantSubmodule π := by
    rw [← hHM.invariantSubmodule_eq_of_not_isCompact_closure hH hE hπ]
    exact NormedSpace.invariantProj_mem_invariantSubmodule hE _ v
  have hv₂_complH := NormedSpace.sub_invariantProj_mem_complementSubmodule hE (π.comp H.subtype) v
  have hv₁_compl : P_H v ∈ NormedSpace.complementSubmodule π := by
    simpa only [sub_sub_cancel] using
      (NormedSpace.complementSubmodule π).sub_mem hv (hcompl_le hv₂_complH)
  have hv₁_zero : NormedSpace.invariantProj hE (π.comp H.subtype) v = 0 := (Submodule.mem_bot ℝ).mp
    ((NormedSpace.isCompl_invariantSubmodule_complementSubmodule hE π).inf_eq_bot ▸
      ⟨hv₁_inv, hv₁_compl⟩)
  rwa [hv₁_zero, sub_zero] at hv₂_complH

/-- If a Hausdorff group `G` has the reflexive Howe--Moore property, `H ≤ G` is non-relatively
compact, and `H` has Banach property `(T_E)` on a reflexive real normed space `E : Type u`, then
`G` has Banach property `(T_E)`. -/
theorem HasReflexiveHoweMooreProperty.hasBanachPropertyT_of_subgroup
    {G : Type v} [Group G] [TopologicalSpace G] [T2Space G]
    (hHM : HasReflexiveHoweMooreProperty.{u, v} G) {H : Subgroup G}
    (hH : ¬ IsCompact (closure (H : Set G)))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hHT : HasBanachPropertyT H E) : HasBanachPropertyT G E := by
  rw [hasBanachPropertyT_iff_complement hE]; intro π hπ hAIV
  let e : NormedSpace.complementSubmodule (π.comp H.subtype) ≃L[ℝ]
      NormedSpace.complementSubmodule π :=
    (LinearIsometryEquiv.ofEq _ _
      (hHM.complementSubmodule_eq_of_not_isCompact_closure hH hE hπ)).toContinuousLinearEquiv
  exact (hasBanachPropertyT_iff_complement hE).mp hHT (π.comp H.subtype) (hπ.restrict H)
    ((hasAlmostInvariantVectors_iff_of_continuousLinearEquiv e fun _ _ ↦ Subtype.ext (by
      simp [e, complementRep_apply])).mpr (hAIV.mono_subgroup H))

/-- A topological group `G` has the *metric Mautner property* (with respect to metric spaces in
universe `u`) if every continuous isometric group action of `G` on a metric space `X : Type u`
admitting a point with non-compact stabilizer has a global fixed point. -/
def HasMetricMautnerProperty (G : Type v) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type u) [MetricSpace X] (ρ : G →* (X ≃ᵢ X)), (∀ x : X, Continuous fun g ↦ ρ g x) →
    (∃ x₀ : X, ¬ IsCompact {g : G | ρ g x₀ = x₀}) → ∃ x : X, ∀ g : G, ρ g x = x

theorem hasMetricMautnerProperty_def (G : Type v) [Group G] [TopologicalSpace G] :
    HasMetricMautnerProperty.{u, v} G =
      ∀ (X : Type u) [MetricSpace X] (ρ : G →* (X ≃ᵢ X)), (∀ x : X, Continuous fun g ↦ ρ g x) →
        (∃ x₀ : X, ¬ IsCompact {g : G | ρ g x₀ = x₀}) → ∃ x : X, ∀ g : G, ρ g x = x := by rfl

@[simp, grind =]
theorem hasMetricMautnerProperty_iff (G : Type v) [Group G] [TopologicalSpace G] :
    HasMetricMautnerProperty.{u, v} G ↔
      ∀ (X : Type u) [MetricSpace X] (ρ : G →* (X ≃ᵢ X)), (∀ x : X, Continuous fun g ↦ ρ g x) →
        (∃ x₀ : X, ¬ IsCompact {g : G | ρ g x₀ = x₀}) → ∃ x : X, ∀ g : G, ρ g x = x := by rfl

/-- Under the metric Mautner property, if a strongly continuous affine isometric action of `G` on a
real normed space `E : Type u` admits a fixed point for a non-relatively compact subgroup `H ≤ G`,
then it admits a global `G`-fixed point. -/
theorem HasMetricMautnerProperty.exists_fixedPoint_affine_of_subgroup_fixedPoint
    {G : Type v} [Group G] [TopologicalSpace G] (hMM : HasMetricMautnerProperty.{u, v} G)
    {H : Subgroup G} (hH : ¬ IsCompact (closure (H : Set G)))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (hρ : IsStronglyContinuousAffine ρ)
    (hfix : ∃ x₀ : E, ∀ h ∈ H, ρ h x₀ = x₀) : ∃ x : E, ∀ g : G, ρ g x = x := by
  obtain ⟨x₀, hx₀⟩ := hfix
  let ρ' : G →* (E ≃ᵢ E) :=
    { toFun := fun g ↦ (ρ g).toIsometryEquiv
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp }
  exact hMM E ρ' hρ ⟨x₀, fun hcomp ↦ hH (hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (fun h hh ↦ hx₀ h hh) (isClosed_eq (hρ x₀) continuous_const)))⟩

end HoweMooreAndMautner

/-! ### 5. Quasi-$1$-Cocycles and Banach Property `(FF_E)` -/

section PropertyFF

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `c : G → E` is a *quasi-1-cocycle* for `π : G →* (E ≃ₗᵢ[ℝ] E)` if the cocycle defect
`‖c (g * h) - (c g + π g (c h))‖` is uniformly bounded over `g, h : G`. -/
def IsQuasiCocycle (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E) : Prop :=
  ∃ D : ℝ, ∀ g h : G, ‖c (g * h) - (c g + π g (c h))‖ ≤ D

theorem isQuasiCocycle_def (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E) :
    IsQuasiCocycle π c = ∃ D : ℝ, ∀ g h : G, ‖c (g * h) - (c g + π g (c h))‖ ≤ D := by rfl

@[simp, grind =] theorem isQuasiCocycle_iff (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E) :
    IsQuasiCocycle π c ↔ ∃ D : ℝ, ∀ g h : G, ‖c (g * h) - (c g + π g (c h))‖ ≤ D := by rfl

/-- Every genuine 1-cocycle is a quasi-1-cocycle. -/
theorem isQuasiCocycle_of_cocycle {π : G →* (E ≃ₗᵢ[ℝ] E)} {c : G → E}
    (hc : ∀ g h : G, c (g * h) = c g + π g (c h)) : IsQuasiCocycle π c :=
  ⟨0, fun g h ↦ by simp [hc g h]⟩

/-- Every bounded map `G → E` is a quasi-1-cocycle for any linear isometric representation. -/
theorem IsQuasiCocycle.of_isBounded_range (π : G →* (E ≃ₗᵢ[ℝ] E)) {c : G → E}
    (hbdd : Bornology.IsBounded (Set.range c)) : IsQuasiCocycle π c := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  refine ⟨3 * max R 0, fun g h ↦ ?_⟩
  have hle : ∀ x : G, ‖c x‖ ≤ max R 0 := fun x ↦
    (by simpa using hR (Set.mem_range_self x) : ‖c x‖ ≤ R).trans (le_max_left _ _)
  calc ‖c (g * h) - (c g + π g (c h))‖
      ≤ ‖c (g * h)‖ + (‖c g‖ + ‖π g (c h)‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ = ‖c (g * h)‖ + (‖c g‖ + ‖c h‖) := by rw [(π g).norm_map]
    _ ≤ 3 * max R 0 := by linarith [hle (g * h), hle g, hle h]

variable (G E) in
/-- A topological group `G` has *Banach property `(FF_E)`* with respect to a real normed space `E`
when every continuous quasi-1-cocycle into any strongly continuous linear isometric representation
of `G` on `E` is bounded. -/
def HasBanachPropertyFF [TopologicalSpace G] : Prop :=
  ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E),
    IsStronglyContinuous π → Continuous c → IsQuasiCocycle π c → Bornology.IsBounded (Set.range c)

theorem hasBanachPropertyFF_def [TopologicalSpace G] : HasBanachPropertyFF G E =
    ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E), IsStronglyContinuous π → Continuous c →
      IsQuasiCocycle π c → Bornology.IsBounded (Set.range c) := by rfl

@[simp, grind =] theorem hasBanachPropertyFF_iff [TopologicalSpace G] : HasBanachPropertyFF G E ↔
    ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (c : G → E), IsStronglyContinuous π → Continuous c →
      IsQuasiCocycle π c → Bornology.IsBounded (Set.range c) := by rfl

/-- On a reflexive real normed space `E`, Banach property `(FF_E)` implies Banach property `(F_E)`.
-/
theorem HasBanachPropertyFF.hasBanachPropertyF [TopologicalSpace G]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hFF : HasBanachPropertyFF G E) : HasBanachPropertyF G E :=
  (hasBanachPropertyF_iff_bounded_cocycle hE).mpr fun π c hπ hc_cont hc_coc ↦
    hFF π c hπ hc_cont (isQuasiCocycle_of_cocycle hc_coc)

/-- Banach property `(FF)` for all complete super-reflexive spaces in universe `u` is equivalent to
Banach property `(FF)` for all complete uniformly convex spaces in universe `u`. -/
theorem hasBanachPropertyFF_forall_superReflexive_iff_uniformConvex [TopologicalSpace G] :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E → HasBanachPropertyFF G E) ↔
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyFF G E) := by
  refine ⟨fun hSR E _ _ _ _ ↦ hSR E (NormedSpace.isSuperReflexive_of_uniformConvexSpace E),
    fun hUC E _ _ _ hE π c hπ hc_cont ⟨D, hD⟩ ↦ ?_⟩
  obtain ⟨N, _, _, _, _, e, he_norm⟩ := hE.exists_invariant_uniformConvex_equiv π
  let π_N := conjLinearRep π e he_norm; let c_N : G → N := fun g ↦ e (c g)
  have hπ_N : IsStronglyContinuous π_N := (isStronglyContinuous_iff _).mpr fun y ↦
    e.continuous.comp ((isStronglyContinuous_iff _).mp hπ (e.symm y))
  have hqc_N : IsQuasiCocycle π_N c_N := ⟨‖(e : E →L[ℝ] N)‖ * D, fun g h ↦ by
    have heq : c_N (g * h) - (c_N g + π_N g (c_N h)) = e (c (g * h) - (c g + π g (c h))) := by
      change e (c (g * h)) - (e (c g) + e (π g (e.symm (e (c h))))) = _
      rw [e.symm_apply_apply, map_sub, map_add]
    exact (heq ▸ e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hD g h) (norm_nonneg _))⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : N)).mp
    (hUC N π_N c_N hπ_N (e.continuous.comp hc_cont) hqc_N)
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨‖(e.symm : N →L[ℝ] E)‖ * R, ?_⟩
  rintro _ ⟨g, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖c g‖ = ‖e.symm (c_N g)‖ := by simp [c_N]
    _ ≤ ‖(e.symm : N →L[ℝ] E)‖ * ‖c_N g‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖(e.symm : N →L[ℝ] E)‖ * R :=
        mul_le_mul_of_nonneg_left (by simpa using hR (Set.mem_range_self g)) (norm_nonneg _)

end PropertyFF

/-! ### 6. Non-Degenerate `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: every finite group has Banach property `(F_E)` for every real normed space
`E`. -/
theorem hasBanachPropertyF_of_finite {G E : Type*} [Group G] [TopologicalSpace G] [Finite G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : HasBanachPropertyF G E :=
  fun ρ _ ↦ exists_fixedPoint_of_finite_affine ρ

/-- Positive witness: every finite group has Banach property `(FF_E)` for every real normed space
`E`. -/
theorem hasBanachPropertyFF_of_finite {G E : Type*} [Group G] [TopologicalSpace G] [Finite G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : HasBanachPropertyFF G E :=
  fun _ c _ _ _ ↦ (Set.finite_range c).isBounded

/-- Positive witness on `[Nontrivial]` carriers: `ℤˣ` has Banach property `(F_ℝ)` and `(FF_ℝ)`. -/
theorem hasBanachPropertyF_and_FF_units_int_real :
    HasBanachPropertyF ℤˣ ℝ ∧ HasBanachPropertyFF ℤˣ ℝ :=
  ⟨hasBanachPropertyF_of_finite, hasBanachPropertyFF_of_finite⟩

/-- Negative witness on `[Nontrivial]` carriers: `Multiplicative ℤ` does not have `(F_ℝ)`. -/
theorem not_hasBanachPropertyF_int_real : ¬ HasBanachPropertyF (Multiplicative ℤ) ℝ := fun hF ↦
  AffineIsometryEquiv.not_exists_fixedPoint_intTranslationAction
    (hF AffineIsometryEquiv.intTranslationAction (IsStronglyContinuousAffine.of_discreteTopology _))

/-- Negative witness on `[Nontrivial]` carriers: `Multiplicative ℤ` does not have `(FF_ℝ)`. -/
theorem not_hasBanachPropertyFF_int_real : ¬ HasBanachPropertyFF (Multiplicative ℤ) ℝ := fun hFF ↦
  not_hasBanachPropertyF_int_real (hFF.hasBanachPropertyF
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := ℝ)))

/-- Every compact topological group satisfies the reflexive Howe--Moore property vacuously. -/
theorem hasReflexiveHoweMooreProperty_of_compactSpace {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] : HasReflexiveHoweMooreProperty.{u, v} G := fun _ _ _ _ _ _ _ _ _ _ ↦ by
  rw [cocompact_eq_bot]; exact tendsto_bot

/-- Every compact topological group satisfies the metric Mautner property vacuously. -/
theorem hasMetricMautnerProperty_of_compactSpace {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] : HasMetricMautnerProperty.{u, v} G := fun _ _ _ hcont ⟨x₀, hnc⟩ ↦
  False.elim (hnc (isClosed_eq (hcont x₀) continuous_const).isCompact)

end Witnesses

end BanachPropertyT
