module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.RepresentationTheory.Basic
public import PaperLib.Algebra.Lie.KostantSlice.Basic
public import TauCeti.Algebra.Lie.AdjointAction.GradingAut
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.AdjointAction.SymmetricInvariants
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Linear
public import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction
public import TauCeti.RepresentationTheory.Pseudoreflection
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Algebra.Lie.Weights.InvariantForm
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.Weyl.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RepresentationTheory.SymmetricAlgebra.OrbitSeparation
import TauCeti.RepresentationTheory.SymmetricAlgebra.ProductOfDegrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weyl Pseudoreflections, Chevalley Invariants, and Kostant Slice Polynomials

For a finite-dimensional semisimple Lie algebra `L` over a characteristic-zero field `K` with
Chevalley--Serre basis `b : LieAlgebra.Basis ι H`, this module establishes:

1. **Weyl pseudoreflections & Chevalley generators**: `# {pseudoreflections of W} = b.cardPosRoots`,
   homogeneous generators `b.chevalleyGenerator a` of degrees `d_a = b.chevalleyDegree a ≥ 1` with
   `∑ a, (d_a - 1) = b.cardPosRoots`, `∏ a, d_a = |W|`, and `W`-orbit separation on `H`.
2. **Chevalley lifts & Kostant slice polynomials** (for `[IsAlgClosed K]`): `Int(L)`- and
   `gradingAut`-invariant lifts `b.chevalleyLift a` satisfying `Ĩ_a(F_pr + x) = I_a(x)`, and slice
   restrictions `b.kostantSlicePoly a` of `(b.kostantExponent j + 1)`-weighted degree `≤ d_a`.

The Chevalley--Kostant isomorphism, its instantiation on stationary Drinfeld--Sokolov coordinates,
and the concrete type `A₁` (`sl₂`) witness live in
`PaperLib.Algebra.Lie.KostantSlice.Invariants`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace LieAlgebra.Basis

universe u v w

/-! ### Section 1: Weyl pseudoreflections and Chevalley--Shephard--Todd generators -/

section Pseudoreflections

private theorem finrank_quotient_fixedSubmodule_ofIdx_eq_one
    {ι_r K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : RootPairing ι_r K M N) (α : ι_r) :
    Module.finrank K
      (M ⧸ (P.weylGroupRootRep (RootPairing.weylGroup.ofIdx P α)).fixedSubmodule) = 1 := by
  have hker : (P.weylGroupRootRep (RootPairing.weylGroup.ofIdx P α)).fixedSubmodule =
      LinearMap.ker (P.coroot' α) := by
    ext x; rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_ker]
    change P.reflection α x = x ↔ P.coroot' α x = 0
    rw [RootPairing.reflection_apply, sub_eq_self, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right (P.ne_zero α), Or.inl⟩
  have hne : P.coroot' α ≠ 0 := fun h0 ↦ (two_ne_zero (α := K)) <| by
    have h2 : P.coroot' α (P.root α) = 0 := by simp [h0]
    rwa [RootPairing.root_coroot'_eq_pairing, P.pairing_same] at h2
  rw [hker]; exact Module.Dual.finrank_quotient_ker_eq_one_of_ne_zero hne

private theorem weylGroup_pseudoreflection_rat_eq_ofIdx
    {ι_r κ : Type*} [Finite ι_r] [Finite κ] (P : RootPairing ι_r ℚ (κ → ℚ) (κ → ℚ))
    [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base) {w : P.weylGroup}
    (hw : Module.finrank ℚ ((κ → ℚ) ⧸ (P.weylGroupRootRep w).fixedSubmodule) = 1) :
    ∃ β : ι_r, w = RootPairing.weylGroup.ofIdx P β := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hw1 : w ≠ 1 := P.weylGroupRootRep.ne_one_of_finrank_quotient_fixedSubmodule_eq_one hw
  set Hw : Submodule ℚ (κ → ℚ) := (P.weylGroupRootRep w).fixedSubmodule
  have hdim : Module.finrank ℚ Hw + 1 = Module.finrank ℚ (κ → ℚ) := by
    have := Submodule.finrank_quotient_add_finrank Hw; omega
  let S := {β : ι_r // ¬ Hw ≤ LinearMap.ker (P.coroot' β)}
  obtain ⟨v, hvHw, hv_avoid⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists Hw (fun s : S ↦ P.coroot' s.1)
      fun s ↦ by by_contra! hall; exact s.2 fun x hx ↦ hall x hx
  have hv_ker : ∀ β : ι_r, P.coroot' β v = 0 → LinearMap.ker (P.coroot' β) = Hw := fun β hβ0 ↦ by
    have hle : Hw ≤ LinearMap.ker (P.coroot' β) := by by_contra h; exact hv_avoid ⟨β, h⟩ hβ0
    have hne : P.coroot' β ≠ 0 := fun h0 ↦ (two_ne_zero (α := ℚ)) <| by
      have h2 : P.coroot' β (P.root β) = 0 := by simp [h0]
      rwa [RootPairing.root_coroot'_eq_pairing, P.pairing_same] at h2
    exact Module.Dual.ker_eq_of_le_of_finrank_add_one (P.coroot' β) hne hle hdim
  obtain ⟨u, huv⟩ := RootPairing.exists_mem_dominantChamber P b v
  let w' : P.weylGroup := u * w * u⁻¹
  have hw'1 : w' ≠ 1 := fun h1 ↦ hw1 <| by
    calc w = u⁻¹ * w' * u := by simp [w', mul_assoc]
      _ = 1 := by rw [h1]; group
  have hw'_stab : w' ∈ MulAction.stabilizer P.weylGroup (u • v) := by
    rw [MulAction.mem_stabilizer_iff]
    have hwv : w • v = v := LinearMap.mem_fixedSubmodule_iff.mp hvHw
    change (u * w * u⁻¹) • (u • v) = u • v; rw [mul_smul, mul_smul, inv_smul_smul, hwv]
  rw [TauCeti.stabilizer_eq_closure_wallReflections P b huv] at hw'_stab
  have hwall_sub : (TauCeti.wallReflections P b (u • v)).Subsingleton := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨i, hi, hi0, rfl⟩ := TauCeti.mem_wallReflections.mp hg₁
    obtain ⟨j, hj, hj0, rfl⟩ := TauCeti.mem_wallReflections.mp hg₂
    suffices i = j by rw [this]
    have h0 : ∀ k, P.coroot' k (u • v) = 0 → P.coroot' (P.weylGroupToPerm u⁻¹ k) v = 0 :=
      fun k hk ↦ by simpa [inv_smul_smul] using (P.coroot'_weylGroupToPerm_smul u⁻¹ k _).trans hk
    have hker_eq := (hv_ker _ (h0 i hi0)).trans (hv_ker _ (h0 j hj0)).symm
    have hker_ij : LinearMap.ker (P.coroot' i) = LinearMap.ker (P.coroot' j) := by
      ext x; simp only [LinearMap.mem_ker]
      rw [← P.coroot'_weylGroupToPerm_smul u⁻¹ i x, ← P.coroot'_weylGroupToPerm_smul u⁻¹ j x,
        ← LinearMap.mem_ker, hker_eq, LinearMap.mem_ker]
    by_contra hij
    let z : κ → ℚ := b.flip.fundamentalCoweightBasis ⟨i, hi⟩
    have hzi : P.coroot' i z = 1 := by
      change P.flip.root' i z = 1
      simpa [z] using b.flip.root'_fundamentalCoweightBasis ⟨i, hi⟩ ⟨i, hi⟩
    have hzj : P.coroot' j z = 0 := by
      change P.flip.root' j z = 0
      have hne : (⟨j, hj⟩ : b.flip.support) ≠ ⟨i, hi⟩ := fun h' ↦ hij (Subtype.ext_iff.mp h').symm
      simpa [z, hne] using b.flip.root'_fundamentalCoweightBasis ⟨j, hj⟩ ⟨i, hi⟩
    exact one_ne_zero (hzi.symm.trans (LinearMap.mem_ker.mp
      (hker_ij.symm ▸ LinearMap.mem_ker.mpr hzj)))
  have hwall_ne : (TauCeti.wallReflections P b (u • v)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Subgroup.closure_empty, Subgroup.mem_bot] at hw'_stab
    exact hw'1 hw'_stab
  obtain ⟨g₀, hg₀⟩ := hwall_ne; obtain ⟨i, -, -, rfl⟩ := TauCeti.mem_wallReflections.mp hg₀
  rw [Set.Subsingleton.eq_singleton_of_mem hwall_sub hg₀] at hw'_stab
  have hsub_le : Subgroup.closure ({RootPairing.weylGroup.ofIdx P i} : Set P.weylGroup) ≤
      { carrier := {1, RootPairing.weylGroup.ofIdx P i}
        mul_mem' := by rintro a c (rfl | rfl) (rfl | rfl) <;> simp
        one_mem' := by simp
        inv_mem' := by rintro a (rfl | rfl) <;> simp } := (Subgroup.closure_le _).mpr (by simp)
  have hw'_eq : w' = RootPairing.weylGroup.ofIdx P i := (hsub_le hw'_stab).resolve_left hw'1
  exact ⟨P.weylGroupToPerm u⁻¹ i, by
    rw [RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj, inv_inv, ← hw'_eq]
    simp [w', mul_assoc]⟩

variable {K : Type u} {L : Type v} {ι : Type w} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}

/-- The Weyl group acts faithfully on `Dual K H` via `weylGroupRootRep`. -/
theorem injective_weylGroupRootRep [H.IsCartanSubalgebra] [IsTriangularizable K H L] :
    Function.Injective (IsKilling.rootSystem H).weylGroupRootRep :=
  fun _ _ h ↦ RootPairing.weylGroup.ext fun x ↦ LinearMap.congr_fun h x

/-- The opposite Weyl group acts faithfully on `H` via `weylGroupCorootRep`. -/
theorem injective_weylGroupCorootRep [H.IsCartanSubalgebra] [IsTriangularizable K H L] :
    Function.Injective (IsKilling.rootSystem H).weylGroupCorootRep := by
  let P := IsKilling.rootSystem H; intro g₁ g₂ h
  obtain ⟨w₁, rfl⟩ := (Subgroup.equivOp P.weylGroup).surjective g₁
  obtain ⟨w₂, rfl⟩ := (Subgroup.equivOp P.weylGroup).surjective g₂
  congr 1; refine RootPairing.weylGroup.ext fun lam ↦ LinearMap.ext fun x ↦ ?_
  exact (RootPairing.Equiv.toLinearMap_weightEquiv (w₁ : P.Aut) lam x).trans
    ((congrArg lam (LinearMap.congr_fun h x)).trans
      (RootPairing.Equiv.toLinearMap_weightEquiv (w₂ : P.Aut) lam x).symm)

/-- Every Weyl group element has equal fixed-space codimension on `H` and on `Dual K H`. -/
theorem finrank_quotient_fixedSubmodule_weylGroupCorootRep
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (w : (IsKilling.rootSystem H).weylGroup) :
    Module.finrank K
        (H ⧸ ((IsKilling.rootSystem H).weylGroupCorootRep
          (Subgroup.equivOp _ w)).fixedSubmodule) =
      Module.finrank K
        (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) := by
  let P := IsKilling.rootSystem H
  rw [← Representation.finrank_quotient_fixedSubmodule_dual P.weylGroupCorootRep]
  have hdual : P.weylGroupCorootRep.dual (Subgroup.equivOp _ w) = P.weylGroupRootRep w⁻¹ := by
    ext lam x
    have hinv : (Subgroup.equivOp P.weylGroup w)⁻¹ = Subgroup.equivOp P.weylGroup w⁻¹ := rfl
    rw [Representation.dual_apply, Module.Dual.transpose_apply, hinv]
    exact (RootPairing.Equiv.toLinearMap_weightEquiv (w⁻¹ : P.Aut) lam x).symm
  rw [hdual, Representation.fixedSubmodule_inv P.weylGroupRootRep]

/-- The Weyl group acting on `Dual K H` is generated by pseudoreflections. -/
theorem pseudoreflectionSubgroup_weylGroupRootRep_eq_top
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] :
    Representation.pseudoreflectionSubgroup (IsKilling.rootSystem H).weylGroupRootRep = ⊤ := by
  let P := IsKilling.rootSystem H; rw [eq_top_iff]; rintro ⟨w, hw⟩ -
  induction hw using RootPairing.weylGroup.induction with
  | mem α =>
    exact Representation.mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one
      P.weylGroupRootRep (finrank_quotient_fixedSubmodule_ofIdx_eq_one P α)
  | one => exact one_mem _
  | mul x y hx hy ihx ihy =>
    exact (show (⟨x * y, Submonoid.mul_mem _ hx hy⟩ : P.weylGroup) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl) ▸
      mul_mem ihx ihy

/-- The opposite Weyl group acting on `H` is generated by pseudoreflections. -/
theorem pseudoreflectionSubgroup_weylGroupCorootRep_eq_top
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] :
    Representation.pseudoreflectionSubgroup (IsKilling.rootSystem H).weylGroupCorootRep = ⊤ := by
  let P := IsKilling.rootSystem H; rw [eq_top_iff]; rintro g -
  obtain ⟨⟨w, hw⟩, rfl⟩ := (Subgroup.equivOp P.weylGroup).surjective g
  induction hw using RootPairing.weylGroup.induction with
  | mem α =>
    apply Representation.mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one
      P.weylGroupCorootRep
    rw [finrank_quotient_fixedSubmodule_weylGroupCorootRep]
    exact finrank_quotient_fixedSubmodule_ofIdx_eq_one P α
  | one => exact one_mem _
  | mul x y hx hy ihx ihy =>
    exact (show Subgroup.equivOp P.weylGroup ⟨x * y, Submonoid.mul_mem _ hx hy⟩ =
        Subgroup.equivOp P.weylGroup ⟨y, hy⟩ * Subgroup.equivOp P.weylGroup ⟨x, hx⟩ from rfl) ▸
      mul_mem ihy ihx

variable [Fintype ι] (b : LieAlgebra.Basis ι H)

private theorem mem_or_neg_mem_closure_of_piAlgebraMap
    {κ ι_r M : Type*} [AddCommGroup M] [Module K M] (e : M ≃ₗ[K] (κ → K))
    {vQ : ι_r → (κ → ℚ)} {vK : ι_r → M} (hv : ∀ α, Pi.algebraMap κ ℚ K (vQ α) = e (vK α))
    {s : Finset ι_r} {α : ι_r}
    (hex : ∃ f : ι_r → ℕ, Function.support f ⊆ (s : Set ι_r) ∧
      (vK α = ∑ j ∈ s, f j • vK j ∨ vK α = -∑ j ∈ s, f j • vK j)) :
    vQ α ∈ AddSubmonoid.closure (vQ '' (s : Set ι_r)) ∨
      -vQ α ∈ AddSubmonoid.closure (vQ '' (s : Set ι_r)) := by
  have hmem : ∀ (x : κ → ℚ) (f : ι_r → ℕ),
      Pi.algebraMap κ ℚ K x = ∑ j ∈ s, f j • Pi.algebraMap κ ℚ K (vQ j) →
      x ∈ AddSubmonoid.closure (vQ '' (s : Set ι_r)) := fun x f hx ↦ by
    have h1 : x = ∑ j ∈ s, f j • vQ j := TauCeti.piAlgebraMap_injective K <| by
      rw [hx, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_nsmul _ _ _).symm
    rw [h1, ← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid]
    exact Submodule.sum_smul_mem _ _ fun j hj ↦ Submodule.subset_span ⟨j, hj, rfl⟩
  obtain ⟨f, -, hf | hf⟩ := hex
  · exact Or.inl <| hmem (vQ α) f <| by
      rw [hv, hf, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_nsmul, hv]
  · exact Or.inr <| hmem (-vQ α) f <| by
      rw [map_neg, hv, ← map_neg, neg_eq_iff_eq_neg.mpr hf, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_nsmul, hv]

private theorem finrank_range_rat_le_of_baseChange {κ : Type*} [Finite κ]
    {fQ : (κ → ℚ) →ₗ[ℚ] (κ → ℚ)} {fK : (κ → K) →ₗ[K] (κ → K)}
    (hinter : ∀ x, Pi.algebraMap κ ℚ K (fQ x) = fK (Pi.algebraMap κ ℚ K x)) :
    Module.finrank ℚ (LinearMap.range fQ) ≤ Module.finrank K (LinearMap.range fK) := by
  let bR := Module.finBasis ℚ (LinearMap.range fQ)
  let g : Fin (Module.finrank ℚ (LinearMap.range fQ)) → (κ → ℚ) := fun t ↦ (bR t : κ → ℚ)
  have hg : LinearIndependent ℚ g :=
    bR.linearIndependent.map' (LinearMap.range fQ).subtype (Submodule.ker_subtype _)
  have hgK : LinearIndependent K (fun t ↦ algebraMap ℚ K ∘ g t) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := K)).mpr hg
  have hmemK : ∀ t, algebraMap ℚ K ∘ g t ∈ LinearMap.range fK := fun t ↦ by
    obtain ⟨x, hx⟩ := (bR t).2
    exact ⟨Pi.algebraMap κ ℚ K x, (hinter x).symm.trans (congrArg (Pi.algebraMap κ ℚ K) hx)⟩
  have hli : LinearIndependent K (fun t ↦ (⟨algebraMap ℚ K ∘ g t, hmemK t⟩ : LinearMap.range fK)) :=
    LinearIndependent.of_comp (LinearMap.range fK).subtype hgK
  simpa using hli.fintype_card_le_finrank

private theorem exists_ofIdx_of_rootPairingBaseChange_rank_one
    {ι_r κ M N : Type*} [Finite ι_r] [Fintype κ] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {P : RootPairing ι_r K M N} {PQ : RootPairing ι_r ℚ (κ → ℚ) (κ → ℚ)}
    [PQ.IsCrystallographic] [PQ.IsReduced] [PQ.IsRootSystem] (bQ : PQ.Base)
    (hPQ_dot : ∀ x y, PQ.toLinearMap x y = x ⬝ᵥ y)
    (eW : M ≃ₗ[K] (κ → K)) (eC : N ≃ₗ[K] (κ → K))
    (hpair : ∀ lam x, P.toLinearMap lam x = eW lam ⬝ᵥ eC x)
    (hr : ∀ α, Pi.algebraMap κ ℚ K (PQ.root α) = eW (P.root α))
    (hc : ∀ α, Pi.algebraMap κ ℚ K (PQ.coroot α) = eC (P.coroot α))
    {w : P.weylGroup} (hw : Module.finrank K (M ⧸ (P.weylGroupRootRep w).fixedSubmodule) = 1) :
    ∃ β : ι_r, w = RootPairing.weylGroup.ofIdx P β := by
  classical
  let PK := TauCeti.rootPairingBaseChange K PQ hPQ_dot
  have hrefl_eW : ∀ (α : ι_r) (lam : M),
      RootPairing.weylGroup.ofIdx PK α • eW lam = eW (RootPairing.weylGroup.ofIdx P α • lam) := by
    intro α lam
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul,
      TauCeti.root_rootPairingBaseChange, hr]
    have hcor : PK.coroot' α (eW lam) = P.coroot' α lam := by
      change PK.toLinearMap (eW lam) (PK.coroot α) = P.toLinearMap lam (P.coroot α)
      rw [TauCeti.toLinearMap_rootPairingBaseChange, TauCeti.coroot_rootPairingBaseChange, hc,
        hpair]
    rw [hcor]
  have hex_wK : ∀ g ∈ P.weylGroup,
      ∃ wK : PK.weylGroup, ∀ lam : M, wK • eW lam = eW (g • lam) := fun g hg ↦ by
    induction hg using RootPairing.weylGroup.induction with
    | mem α => exact ⟨RootPairing.weylGroup.ofIdx PK α, hrefl_eW α⟩
    | one => exact ⟨1, fun _ ↦ by simp⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, fun lam ↦ by rw [mul_smul, hw₂, hw₁, mul_smul]⟩
  obtain ⟨wK, hwK⟩ := hex_wK w.1 w.2
  let wQ : PQ.weylGroup := (TauCeti.weylGroupBaseChangeEquiv K PQ hPQ_dot).symm wK
  have hwQ_smul : ∀ x : κ → ℚ, Pi.algebraMap κ ℚ K (wQ • x) = wK • Pi.algebraMap κ ℚ K x :=
    fun x ↦ (TauCeti.weylGroupBaseChangeEquiv_symm_smul K PQ hPQ_dot wK x).symm
  have hw1 : w ≠ 1 := P.weylGroupRootRep.ne_one_of_finrank_quotient_fixedSubmodule_eq_one hw
  have hwQ1 : wQ ≠ 1 := fun h1 ↦ hw1 <| RootPairing.weylGroup.ext fun lam ↦ eW.injective <| by
    have hK1 : wK = 1 := by
      simpa [wQ] using congrArg (TauCeti.weylGroupBaseChangeEquiv K PQ hPQ_dot) h1
    change eW ((w : P.Aut) • lam) = eW lam
    rw [← hwK lam, hK1, one_smul]
  let fQ : (κ → ℚ) →ₗ[ℚ] (κ → ℚ) := PQ.weylGroupRootRep wQ - LinearMap.id
  let fK : (κ → K) →ₗ[K] (κ → K) := PK.weylGroupRootRep wK - LinearMap.id
  have hfK_rk : Module.finrank K (LinearMap.range fK) = 1 := by
    have heq_fK : fK = eW.toLinearMap ∘ₗ (P.weylGroupRootRep w - LinearMap.id) ∘ₗ
        eW.symm.toLinearMap := LinearMap.ext fun x ↦ by
      have h := hwK (eW.symm x); rw [LinearEquiv.apply_symm_apply] at h
      change wK • x - x = eW ((w : P.Aut) • eW.symm x - eW.symm x)
      rw [map_sub, LinearEquiv.apply_symm_apply, h]
    have hkerK := (LinearMap.quotKerEquivRange (P.weylGroupRootRep w - LinearMap.id)).finrank_eq
    rw [← LinearMap.fixedSubmodule_eq_ker] at hkerK
    rw [heq_fK, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearEquiv.finrank_map_eq, ← hkerK, hw]
  have hfQ_pos : 0 < Module.finrank ℚ (LinearMap.range fQ) := by
    by_contra! h0
    have hbot : LinearMap.range fQ = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    exact hwQ1 <| RootPairing.weylGroup.ext fun x ↦
      sub_eq_zero.mp <| (Submodule.mem_bot ℚ).mp (hbot ▸ LinearMap.mem_range_self fQ x)
  have hfQ_le : Module.finrank ℚ (LinearMap.range fQ) ≤ 1 :=
    hfK_rk ▸ finrank_range_rat_le_of_baseChange fun x ↦ by
      change Pi.algebraMap κ ℚ K (wQ • x - x) = wK • Pi.algebraMap κ ℚ K x - Pi.algebraMap κ ℚ K x
      rw [map_sub, hwQ_smul]
  have hfQ_rk : Module.finrank ℚ ((κ → ℚ) ⧸ (PQ.weylGroupRootRep wQ).fixedSubmodule) = 1 := by
    rw [LinearMap.fixedSubmodule_eq_ker, (LinearMap.quotKerEquivRange fQ).finrank_eq]; omega
  obtain ⟨β, hβ⟩ := weylGroup_pseudoreflection_rat_eq_ofIdx PQ bQ hfQ_rk
  refine ⟨β, RootPairing.weylGroup.ext fun lam ↦ eW.injective ?_⟩
  have hwK_eq : wK = RootPairing.weylGroup.ofIdx PK β := by
    simpa [wQ] using congrArg (TauCeti.weylGroupBaseChangeEquiv K PQ hPQ_dot) hβ
  change eW ((w : P.Aut) • lam) = eW (RootPairing.weylGroup.ofIdx P β • lam)
  rw [← hwK lam, hwK_eq, hrefl_eW]

private theorem exists_rat_rootPairing_of_base
    {ι_r M N : Type*} [Finite ι_r] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι_r K M N) [P.IsCrystallographic] [P.IsRootSystem] (bP : P.Base) :
    ∃ PQ : RootPairing ι_r ℚ (bP.support → ℚ) (bP.support → ℚ),
      (∀ lam x, P.toLinearMap lam x =
        bP.toWeightBasis.equivFun lam ⬝ᵥ bP.fundamentalCoweightBasis.equivFun x) ∧
      (∀ x y, PQ.toLinearMap x y = x ⬝ᵥ y) ∧
      PQ.reflectionPerm = P.reflectionPerm ∧
      (∀ α, Pi.algebraMap _ ℚ K (PQ.root α) = bP.toWeightBasis.equivFun (P.root α)) ∧
      (∀ α, Pi.algebraMap _ ℚ K (PQ.coroot α) =
        bP.fundamentalCoweightBasis.equivFun (P.coroot α)) := by
  classical
  let eW : M ≃ₗ[K] (bP.support → K) := bP.toWeightBasis.equivFun
  let eC : N ≃ₗ[K] (bP.support → K) := bP.fundamentalCoweightBasis.equivFun
  have hpair_K : ∀ (lam : M) (x : N), P.toLinearMap lam x = eW lam ⬝ᵥ eC x := fun lam x ↦ by
    conv_lhs => rw [← bP.toWeightBasis.sum_equivFun lam]
    rw [map_sum, LinearMap.sum_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, bP.toWeightBasis_apply]
    conv_lhs => rw [← bP.fundamentalCoweightBasis.sum_equivFun x]
    rw [map_sum]; congr 1
    have h1 : ∀ j, P.toLinearMap (P.root i.1) (eC x j • bP.fundamentalCoweightBasis j) =
        if i = j then eC x j else 0 := fun j ↦ by
      rw [map_smul, smul_eq_mul]
      have hrt : P.toLinearMap (P.root i.1) (bP.fundamentalCoweightBasis j) =
          P.root' i.1 (bP.fundamentalCoweightBasis j) := rfl
      rw [hrt, bP.root'_fundamentalCoweightBasis]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j]; simp
  have hrQ_ex : ∀ α : ι_r,
      ∃ r : bP.support → ℚ, Pi.algebraMap _ ℚ K r = eW (P.root α) := fun α ↦ by
    obtain ⟨f, -, -, hf⟩ := bP.exists_root_eq_sum_int α
    refine ⟨fun i ↦ (f i.1 : ℚ), funext fun i ↦ ?_⟩
    have hsum : P.root α = bP.toWeightBasis.equivFun.symm (fun j ↦ (f j.1 : K)) := by
      rw [hf, Module.Basis.equivFun_symm_apply, ← Finset.sum_coe_sort bP.support]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul K, bP.toWeightBasis_apply]
    change algebraMap ℚ K (f i.1 : ℚ) = eW (P.root α) i
    rw [map_intCast, hsum, LinearEquiv.apply_symm_apply]
  choose rQ hrQ using hrQ_ex
  let cQ : ι_r → (bP.support → ℚ) := fun α i ↦ (P.pairingIn ℤ i.1 α : ℚ)
  have hcQ : ∀ α : ι_r, Pi.algebraMap _ ℚ K (cQ α) = eC (P.coroot α) := fun α ↦ by
    ext i; change algebraMap ℚ K (P.pairingIn ℤ i.1 α : ℚ) =
      bP.fundamentalCoweightBasis.repr (P.coroot α) i
    rw [bP.fundamentalCoweightBasis_repr, P.root'_coroot_eq_pairing,
      ← P.algebraMap_pairingIn ℤ i.1 α]; simp
  have hpQ : ∀ α β : ι_r, algebraMap ℚ K (rQ β ⬝ᵥ cQ α) = P.pairing β α := fun α β ↦ by
    rw [RingHom.map_dotProduct]
    change Pi.algebraMap _ ℚ K (rQ β) ⬝ᵥ Pi.algebraMap _ ℚ K (cQ α) = P.pairing β α
    rw [hrQ, hcQ, ← hpair_K, P.root_coroot_eq_pairing]
  refine ⟨{ toLinearMap := dotProductBilin ℚ ℚ
            root := ⟨rQ, fun _ _ h ↦ P.root.injective <| eW.injective <| by rw [← hrQ, ← hrQ, h]⟩
            coroot := ⟨cQ, fun _ _ h ↦ P.coroot.injective <| eC.injective <| by
              rw [← hcQ, ← hcQ, h]⟩
            root_coroot_two := fun α ↦ FaithfulSMul.algebraMap_injective ℚ K <| by
              change algebraMap ℚ K (rQ α ⬝ᵥ cQ α) = algebraMap ℚ K 2
              rw [hpQ α α, P.pairing_same α, map_ofNat]
            reflectionPerm := P.reflectionPerm
            reflectionPerm_root := fun α β ↦ TauCeti.piAlgebraMap_injective K <| by
              change Pi.algebraMap _ ℚ K (rQ β - (rQ β ⬝ᵥ cQ α) • rQ α) =
                Pi.algebraMap _ ℚ K (rQ (P.reflectionPerm α β))
              have h := congrArg eW (P.reflectionPerm_root α β)
              rw [map_sub, map_smul, P.root_coroot_eq_pairing, ← hrQ, ← hrQ, ← hrQ, ← hpQ α β] at h
              ext i; simpa [TauCeti.piAlgebraMap_apply, map_sub, map_mul] using congrFun h i
            reflectionPerm_coroot := fun α β ↦ TauCeti.piAlgebraMap_injective K <| by
              change Pi.algebraMap _ ℚ K (cQ β - (rQ α ⬝ᵥ cQ β) • cQ α) =
                Pi.algebraMap _ ℚ K (cQ (P.reflectionPerm α β))
              have h := congrArg eC (P.reflectionPerm_coroot α β)
              rw [map_sub, map_smul, P.root_coroot_eq_pairing, ← hcQ, ← hcQ, ← hcQ, ← hpQ β α] at h
              ext i; simpa [TauCeti.piAlgebraMap_apply, map_sub, map_mul] using congrFun h i },
    hpair_K, fun _ _ ↦ rfl, rfl, hrQ, hcQ⟩

private theorem exists_ofIdx_of_rootSystem_rank_one
    {ι_r M N : Type*} [Finite ι_r] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι_r K M N) [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    (bP : P.Base) {w : P.weylGroup}
    (hw : Module.finrank K (M ⧸ (P.weylGroupRootRep w).fixedSubmodule) = 1) :
    ∃ β : ι_r, w = RootPairing.weylGroup.ofIdx P β := by
  classical
  let eW : M ≃ₗ[K] (bP.support → K) := bP.toWeightBasis.equivFun
  let eC : N ≃ₗ[K] (bP.support → K) := bP.fundamentalCoweightBasis.equivFun
  obtain ⟨PQ, hpair_K, hPQ_dot, hPQ_refl, hrQ, hcQ⟩ := exists_rat_rootPairing_of_base P bP
  let PK := TauCeti.rootPairingBaseChange K PQ hPQ_dot
  have hPK_root : ∀ α : ι_r, PK.root α = eW (P.root α) := fun α ↦
    (TauCeti.root_rootPairingBaseChange K PQ hPQ_dot α).trans (hrQ α)
  have hPK_coroot : ∀ α : ι_r, PK.coroot α = eC (P.coroot α) := fun α ↦
    (TauCeti.coroot_rootPairingBaseChange K PQ hPQ_dot α).trans (hcQ α)
  let _ : PQ.IsCrystallographic := ⟨fun α β ↦ ⟨P.pairingIn ℤ α β,
    FaithfulSMul.algebraMap_injective ℚ K <| by
      rw [← TauCeti.pairing_rootPairingBaseChange K PQ hPQ_dot, ← PK.root_coroot_eq_pairing,
        TauCeti.toLinearMap_rootPairingBaseChange, hPK_root, hPK_coroot, ← hpair_K,
        P.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ α β]; simp⟩⟩
  let _ : PQ.IsReduced := ⟨fun α β hdep ↦ by
    have hdepK : ¬ LinearIndependent K ![P.root α, P.root β] := fun hli ↦ hdep <|
      (TauCeti.linearIndependent_pair_root_rootPairingBaseChange_iff K PQ hPQ_dot α β).mp <| by
        have h1 : LinearIndependent K (eW.toLinearMap ∘ ![P.root α, P.root β]) :=
          hli.map' eW.toLinearMap eW.ker
        have heq : ![PK.root α, PK.root β] = eW.toLinearMap ∘ ![P.root α, P.root β] := by
          ext k j; fin_cases k <;> simp [hPK_root]
        rwa [heq]
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) α β hdepK with h | h
    · exact Or.inl (congrArg PQ.root (P.root.injective h))
    · right
      have hneg : α = P.reflectionPerm β β := P.root.injective <| by
        rw [h, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      have hnegQ : α = PQ.reflectionPerm β β := by rw [hPQ_refl]; exact hneg
      rw [hnegQ, PQ.root_reflectionPerm, PQ.reflection_apply_self]⟩
  have hli_rootQ : LinearIndependent ℚ (fun i : bP.support ↦ PQ.root i.1) := by
    have h1 : LinearIndependent K (eW.toLinearMap ∘ fun i : bP.support ↦ P.root i.1) :=
      bP.linearIndepOn_root.map' eW.toLinearMap eW.ker
    have heq : (fun i : bP.support ↦ ⇑(algebraMap ℚ K) ∘ PQ.root i.1) =
        eW.toLinearMap ∘ fun i : bP.support ↦ P.root i.1 := by
      ext i j; exact congrFun (hrQ i.1) j
    exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := K)).mp (heq ▸ h1)
  have hli_corootQ : LinearIndependent ℚ (fun i : bP.support ↦ PQ.coroot i.1) := by
    have h1 : LinearIndependent K (eC.toLinearMap ∘ fun i : bP.support ↦ P.coroot i.1) :=
      bP.linearIndepOn_coroot.map' eC.toLinearMap eC.ker
    have heq : (fun i : bP.support ↦ ⇑(algebraMap ℚ K) ∘ PQ.coroot i.1) =
        eC.toLinearMap ∘ fun i : bP.support ↦ P.coroot i.1 := by
      ext i j; exact congrFun (hcQ i.1) j
    exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := K)).mp (heq ▸ h1)
  let _ : PQ.IsRootSystem :=
    ⟨top_unique <| (Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card hli_rootQ, Module.finrank_pi]) ▸
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩),
      top_unique <| (Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card hli_corootQ, Module.finrank_pi]) ▸
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩)⟩
  let bQ : PQ.Base :=
    { support := bP.support
      linearIndepOn_root := hli_rootQ
      linearIndepOn_coroot := hli_corootQ
      root_mem_or_neg_mem := fun α ↦ mem_or_neg_mem_closure_of_piAlgebraMap eW hrQ
        (bP.exists_root_eq_sum_nat_or_neg α)
      coroot_mem_or_neg_mem := fun α ↦ mem_or_neg_mem_closure_of_piAlgebraMap eC hcQ
        (bP.flip.exists_root_eq_sum_nat_or_neg α) }
  exact exists_ofIdx_of_rootPairingBaseChange_rank_one bQ hPQ_dot eW eC hpair_K hrQ hcQ hw

/-- Every pseudoreflection of `W` on `Dual K H` is the reflection across a unique positive root. -/
theorem finrank_quotient_fixedSubmodule_weylGroupRootRep_eq_one_iff
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (w : (IsKilling.rootSystem H).weylGroup) :
    Module.finrank K
        (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) = 1 ↔
      ∃ α ∈ TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base,
        w = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α := by
  classical
  let P := IsKilling.rootSystem H
  refine ⟨fun hw ↦ ?_, fun h ↦ by
    obtain ⟨α, -, rfl⟩ := h; exact finrank_quotient_fixedSubmodule_ofIdx_eq_one P α⟩
  obtain ⟨β, hw_ofIdx⟩ := exists_ofIdx_of_rootSystem_rank_one P b.base hw
  rcases TauCeti.mem_posRoots_or_mem_negRoots P b.base β with hpos | hneg
  · exact ⟨β, (TauCeti.mem_posRootsFinset P b.base β).mpr hpos, hw_ofIdx⟩
  · refine ⟨P.reflectionPerm β β, (TauCeti.mem_posRootsFinset P b.base _).mpr ?_, ?_⟩
    · rw [← TauCeti.reflectionPerm_self_mem_negRoots_iff_mem_posRoots P b.base]; simpa using hneg
    · rw [hw_ofIdx]; refine RootPairing.weylGroup.ext fun lam ↦ ?_
      let _ := P.indexNeg; change P.reflection β lam = P.reflection (-β) lam
      rw [RootPairing.reflection_indexNeg_neg]

/-- The number of pseudoreflections of `W` on `Dual K H` equals `b.cardPosRoots`. -/
theorem card_pseudoreflections_weylGroupRootRep [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    [Fintype (IsKilling.rootSystem H).weylGroup]
    [DecidablePred fun w : (IsKilling.rootSystem H).weylGroup ↦
      Module.finrank K
        (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) = 1] :
    (Finset.univ.filter fun w : (IsKilling.rootSystem H).weylGroup ↦
      Module.finrank K
        (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) = 1).card =
      b.cardPosRoots := by
  let P := IsKilling.rootSystem H; rw [b.cardPosRoots_eq]; symm
  refine Finset.card_bij (fun α _ ↦ RootPairing.weylGroup.ofIdx P α)
    (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (b.finrank_quotient_fixedSubmodule_weylGroupRootRep_eq_one_iff _).mpr ⟨α, hα, rfl⟩⟩)
    (fun α hα β hβ heq ↦ ?_) (fun w hw ↦ ?_)
  · have hrefl : ∀ x, P.reflection α x = P.reflection β x := fun x ↦ by
      simpa using congrArg (fun g : P.weylGroup ↦ g • x) heq
    have hmove : P.reflection α (P.root α) ≠ P.root α := fun hneg ↦ by
      rw [RootPairing.reflection_apply_self] at hneg
      have h2 : (2 : K) • P.root α = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg.symm
      exact P.ne_zero α ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    exact TauCeti.eq_of_isPos_of_reflection_eq
      ((TauCeti.mem_posRoots P b.base α).mp ((TauCeti.mem_posRootsFinset P b.base α).mp hα))
      ((TauCeti.mem_posRoots P b.base β).mp ((TauCeti.mem_posRootsFinset P b.base β).mp hβ))
      (hrefl (P.root α)) hmove
  · obtain ⟨α, hα, rfl⟩ := (b.finrank_quotient_fixedSubmodule_weylGroupRootRep_eq_one_iff w).mp
      (Finset.mem_filter.mp hw).2
    exact ⟨α, hα, rfl⟩

/-- The number of pseudoreflections of `W` acting on `H` equals `b.cardPosRoots`. -/
theorem card_pseudoreflections_weylGroupCorootRep
    [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    [Fintype (IsKilling.rootSystem H).weylGroup.op]
    [DecidablePred fun g : (IsKilling.rootSystem H).weylGroup.op ↦
      Module.finrank K
        (H ⧸ ((IsKilling.rootSystem H).weylGroupCorootRep g).fixedSubmodule) = 1] :
    (Finset.univ.filter fun g : (IsKilling.rootSystem H).weylGroup.op ↦
      Module.finrank K
        (H ⧸ ((IsKilling.rootSystem H).weylGroupCorootRep g).fixedSubmodule) = 1).card =
      b.cardPosRoots := by
  classical
  let P := IsKilling.rootSystem H
  let _ : Fintype P.weylGroup := Fintype.ofEquiv P.weylGroup.op (Subgroup.equivOp P.weylGroup).symm
  rw [← b.card_pseudoreflections_weylGroupRootRep]
  refine Finset.card_equiv (Subgroup.equivOp P.weylGroup).symm fun g ↦ ?_
  obtain ⟨w, rfl⟩ := (Subgroup.equivOp P.weylGroup).surjective g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsymm : (Subgroup.equivOp P.weylGroup).symm (Subgroup.equivOp P.weylGroup w) = w :=
    (Subgroup.equivOp P.weylGroup).symm_apply_apply w
  rw [hsymm, finrank_quotient_fixedSubmodule_weylGroupCorootRep]

end Pseudoreflections

/-! ### Section 2: Chevalley generators, orbits, and `Int(L)`-invariant lifts -/

section ChevalleyGenerators

variable {K : Type u} {L : Type v} {ι : Type w} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}

private theorem exists_chevalleyGenerators [Finite ι] (b : LieAlgebra.Basis ι H) :
    let _ : Fintype ι := Fintype.ofFinite ι
    let := b.isCartanSubalgebra; let := b.isTriangularizable
    ∃ (I : ι → (IsKilling.rootSystem H).weylGroupCorootRep.dual.symmetricAlgebraInvariants)
      (d : ι → ℕ), (∀ a, 1 ≤ d a) ∧
      (∀ a, (I a : SymmetricAlgebra K (Dual K H)) ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Dual K H) (d a)) ∧
      Function.Bijective (MvPolynomial.aeval (R := K) I) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let := b.isCartanSubalgebra; let := b.isTriangularizable; classical
  let P := IsKilling.rootSystem H
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  let _ : Fintype P.weylGroup.op := Fintype.ofEquiv P.weylGroup (Subgroup.equivOp P.weylGroup)
  let _ : Invertible (Fintype.card P.weylGroup.op : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hps : P.weylGroupCorootRep.pseudoreflectionSubgroup = ⊤ :=
    pseudoreflectionSubgroup_weylGroupCorootRep_eq_top
  obtain ⟨f, hf, hbij⟩ := P.weylGroupCorootRep
    |>.exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top hps
  let eqv : ι ≃ Fin (Module.finrank K H) := Fintype.equivFinOfCardEq
    (by rw [b.finrank_cartan, Nat.card_eq_fintype_card])
  choose d hd_pos hd_hom using hf
  refine ⟨fun a ↦ f (eqv a), fun a ↦ d (eqv a), fun a ↦ hd_pos (eqv a), fun a ↦ hd_hom (eqv a), ?_⟩
  have hcomp : MvPolynomial.aeval (R := K) (fun a ↦ f (eqv a)) =
      (MvPolynomial.aeval (R := K) f).comp (MvPolynomial.renameEquiv K eqv).toAlgHom := by
    ext a; simp
  rw [hcomp, AlgHom.coe_comp]; exact hbij.comp (MvPolynomial.renameEquiv K eqv).bijective

variable [Fintype ι] (b : LieAlgebra.Basis ι H)

/-- Chosen homogeneous Chevalley--Shephard--Todd generators `I_a ∈ S(Dual K H)^W` indexed by `ι`. -/
noncomputable def chevalleyGenerator (a : ι) :
    let := b.isCartanSubalgebra; let := b.isTriangularizable
    (IsKilling.rootSystem H).weylGroupCorootRep.dual.symmetricAlgebraInvariants :=
  (exists_chevalleyGenerators b).choose a

/-- Positive homogeneous degree `d_a ≥ 1` of the basic `W`-invariant `b.chevalleyGenerator a`. -/
noncomputable def chevalleyDegree (a : ι) : ℕ := (exists_chevalleyGenerators b).choose_spec.choose a

/-- Every fundamental invariant degree `b.chevalleyDegree a` is at least `1`. -/
theorem one_le_chevalleyDegree (a : ι) : 1 ≤ b.chevalleyDegree a :=
  (exists_chevalleyGenerators b).choose_spec.choose_spec.1 a

/-- Each `b.chevalleyGenerator a` is homogeneous of degree `b.chevalleyDegree a`. -/
theorem chevalleyGenerator_mem_homogeneousSubmodule (a : ι) :
    let := b.isCartanSubalgebra; let := b.isTriangularizable
    (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Dual K H) (b.chevalleyDegree a) :=
  (exists_chevalleyGenerators b).choose_spec.choose_spec.2.1 a

/-- Evaluation of `(b.chevalleyGenerator a)` gives `MvPolynomial ι K ≃ S(Dual K H)^W`. -/
theorem bijective_aeval_chevalleyGenerator :
    let := b.isCartanSubalgebra; let := b.isTriangularizable
    Function.Bijective (MvPolynomial.aeval (R := K) b.chevalleyGenerator) :=
  (exists_chevalleyGenerators b).choose_spec.choose_spec.2.2

/-- Polynomial evaluation `I_a(x)` of the `a`-th Chevalley generator at `x : H`. -/
noncomputable def chevalleyEval (a : ι) (x : H) : K :=
  let := b.isCartanSubalgebra; let := b.isTriangularizable
  SymmetricAlgebra.lift (Dual.eval K H x) (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H))

/-- Definitional formula for `chevalleyEval`. -/
theorem chevalleyEval_def (a : ι) (x : H) :
    b.chevalleyEval a x =
      let := b.isCartanSubalgebra; let := b.isTriangularizable
      SymmetricAlgebra.lift (Dual.eval K H x)
        (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)) := by rw [chevalleyEval]

/-- Homogeneity of `I_a`: `I_a(c • x) = c ^ d_a * I_a(x)` for all `c : K` and `x : H`. -/
theorem chevalleyEval_smul (a : ι) (c : K) (x : H) :
    b.chevalleyEval a (c • x) = c ^ b.chevalleyDegree a * b.chevalleyEval a x := by
  let := b.isCartanSubalgebra; let := b.isTriangularizable
  rw [chevalleyEval, chevalleyEval, map_smul,
    TauCeti.SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule K (Dual K H)
      (Dual.eval K H x) c (b.chevalleyGenerator_mem_homogeneousSubmodule a), smul_eq_mul]

/-- Negation scaling of `I_a`: `I_a(-x) = (-1) ^ d_a * I_a(x)`. -/
theorem chevalleyEval_neg (a : ι) (x : H) :
    b.chevalleyEval a (-x) = (-1 : K) ^ b.chevalleyDegree a * b.chevalleyEval a x := by
  simpa using b.chevalleyEval_smul a (-1) x

/-- Sum of fundamental degrees minus one: `∑ a, (d_a - 1) = b.cardPosRoots`. -/
theorem sum_chevalleyDegree_sub_one : ∑ a : ι, (b.chevalleyDegree a - 1) = b.cardPosRoots := by
  let := b.isCartanSubalgebra; let := b.isTriangularizable; classical
  let P := IsKilling.rootSystem H
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  let _ : Fintype P.weylGroup.op := Fintype.ofEquiv P.weylGroup (Subgroup.equivOp P.weylGroup)
  rw [P.weylGroupCorootRep.sum_sub_one_eq_card_of_bijective_aeval_symmetricAlgebraInvariants_dual
    injective_weylGroupCorootRep b.chevalleyGenerator_mem_homogeneousSubmodule
    b.bijective_aeval_chevalleyGenerator]
  exact b.card_pseudoreflections_weylGroupCorootRep

/-- Product of fundamental degrees equals `|W|`. -/
theorem prod_chevalleyDegree [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    [Fintype (IsKilling.rootSystem H).weylGroup] :
    ∏ a : ι, b.chevalleyDegree a = Fintype.card (IsKilling.rootSystem H).weylGroup := by
  classical
  let P := IsKilling.rootSystem H
  let _ : Fintype P.weylGroup.op := Fintype.ofEquiv P.weylGroup (Subgroup.equivOp P.weylGroup)
  rw [← Fintype.card_congr (Subgroup.equivOp P.weylGroup).symm]
  exact P.weylGroupCorootRep.dual.prod_eq_card_of_bijective_aeval_symmetricAlgebraInvariants
    (P.weylGroupCorootRep.dual_injective_iff.mpr injective_weylGroupCorootRep)
    b.chevalleyGenerator_mem_homogeneousSubmodule b.bijective_aeval_chevalleyGenerator

/-- `W`-invariance of `b.chevalleyEval`: `I_a(w • x) = I_a(x)` for every `w ∈ W` and `x ∈ H`. -/
theorem chevalleyEval_coweightEquiv [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (a : ι) (w : (IsKilling.rootSystem H).weylGroup) (x : H) :
    b.chevalleyEval a ((w : (IsKilling.rootSystem H).Aut).coweightEquiv x) =
      b.chevalleyEval a x := by
  let P := IsKilling.rootSystem H; rw [b.chevalleyEval_def, b.chevalleyEval_def]
  have htr := P.weylGroupCorootRep.lift_eval_symmetricAlgebra_dual (Subgroup.equivOp _ w)⁻¹ x
    (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H))
  rw [inv_inv, (P.weylGroupCorootRep.dual.mem_symmetricAlgebraInvariants _).mp
    (b.chevalleyGenerator a).2 (Subgroup.equivOp _ w)⁻¹] at htr
  exact htr.symm

/-- **Orbit separation on `H` by the basic Chevalley generators**:
`(∀ a, I_a(x) = I_a(y)) ↔ ∃ w ∈ W, y = w • x`. -/
theorem forall_chevalleyEval_eq_iff [H.IsCartanSubalgebra] [IsTriangularizable K H L] (x y : H) :
    (∀ a : ι, b.chevalleyEval a x = b.chevalleyEval a y) ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        y = (w : (IsKilling.rootSystem H).Aut).coweightEquiv x := by
  let P := IsKilling.rootSystem H
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Finite P.weylGroup.op := Finite.of_equiv P.weylGroup (Subgroup.equivOp P.weylGroup)
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ a ↦ hw ▸ (b.chevalleyEval_coweightEquiv a w x).symm⟩
  have hall : ∀ p ∈ P.weylGroupCorootRep.dual.symmetricAlgebraInvariants,
      SymmetricAlgebra.lift (Dual.eval K H x) p =
        SymmetricAlgebra.lift (Dual.eval K H y) p := fun p hp ↦ by
    obtain ⟨q, hq⟩ := b.bijective_aeval_chevalleyGenerator.2 ⟨p, hp⟩
    let φ : MvPolynomial ι K →ₐ[K] SymmetricAlgebra K (Dual K H) :=
      MvPolynomial.aeval (fun a ↦ (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)))
    have hp_eq : p = φ q := by
      simpa [φ, MvPolynomial.comp_aeval] using (congrArg Subtype.val hq).symm
    rw [hp_eq]
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun a ↦ by
      simpa [φ, b.chevalleyEval_def] using h a :
      (SymmetricAlgebra.lift (Dual.eval K H x)).comp φ =
        (SymmetricAlgebra.lift (Dual.eval K H y)).comp φ) q
  obtain ⟨g, hg⟩ :=
    P.weylGroupCorootRep.forall_mem_symmetricAlgebraInvariants_lift_eval_eq_iff.mp hall
  obtain ⟨w, rfl⟩ := (Subgroup.equivOp P.weylGroup).surjective g
  exact ⟨w, hg.symm⟩

/-- **Shifted residue equivalence (Chevalley invariants vs. shifted Weyl orbits)**:
`(∀ a, I_a(x + ρ^∨) = I_a(y + ρ^∨)) ↔ ∃ w ∈ W, y + ρ^∨ = w • (x + ρ^∨)`. -/
theorem chevalleyEval_add_principalCoroot_eq_iff_exists_weylGroup
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (x y : H) :
    (∀ a : ι, b.chevalleyEval a (x + b.principalCoroot) =
        b.chevalleyEval a (y + b.principalCoroot)) ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        y + b.principalCoroot =
          (w : (IsKilling.rootSystem H).Aut).coweightEquiv (x + b.principalCoroot) :=
  b.forall_chevalleyEval_eq_iff (x + b.principalCoroot) (y + b.principalCoroot)

/-- Shifted Kostant exponent weight `w(j) = b.kostantExponent j + 1 ≥ 2` on slice coordinates. -/
noncomputable def kostantSliceWeight (j : ι) : ℕ := b.kostantExponent j + 1

/-- Definitional formula for `kostantSliceWeight`. -/
theorem kostantSliceWeight_def (j : ι) : b.kostantSliceWeight j = b.kostantExponent j + 1 := by
  rw [kostantSliceWeight]

/-- Every Kostant slice coordinate weight is at least `2`. -/
theorem two_le_kostantSliceWeight (j : ι) : 2 ≤ b.kostantSliceWeight j := by
  have := b.one_le_kostantExponent j; rw [kostantSliceWeight_def]; omega

/-- Point on the shifted Kostant slice `F_pr - ρ^∨ + ∑ j, t_j • s_j`. -/
noncomputable def kostantSlicePoint (t : ι → K) : L :=
  b.principalF - (b.principalCoroot : L) + ∑ j : ι, t j • (b.kostantSliceBasis j : L)

/-- Definitional formula for `kostantSlicePoint`. -/
theorem kostantSlicePoint_def (t : ι → K) :
    b.kostantSlicePoint t =
      b.principalF - (b.principalCoroot : L) + ∑ j : ι, t j • (b.kostantSliceBasis j : L) := by
  rw [kostantSlicePoint]

/-- Internal direct sum decomposition of `L` into the integer eigenspaces of `ad ρ^∨`. -/
theorem isInternal_eigenspace_principalCoroot :
    DirectSum.IsInternal fun j : ℤ ↦ (ad K L (b.principalCoroot : L)).eigenspace (j : K) :=
  (funext fun j ↦ (b.principalGrade_def j).symm :
    (fun j : ℤ ↦ (ad K L (b.principalCoroot : L)).eigenspace (j : K)) = b.principalGrade) ▸
    b.isInternal_principalGrade

end ChevalleyGenerators

/-! ### Section 3: Chevalley lifts `Ĩ_a` and Kostant slice restriction polynomials -/

section ChevalleyLifts

variable {K : Type u} {L : Type v} {ι : Type w} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
  (b : LieAlgebra.Basis ι H)

omit [IsAlgClosed K] [Fintype ι] in
private theorem map_cartanEquivDual_symm_mem_linearInvariants
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] {p : SymmetricAlgebra K (Dual K H)}
    (hp : p ∈ (IsKilling.rootSystem H).weylGroupCorootRep.dual.symmetricAlgebraInvariants) :
    (SymmetricAlgebra.mapEquiv K (IsKilling.cartanEquivDual H)).symm p ∈
      TauCeti.linearInvariants H := by
  let P := IsKilling.rootSystem H; rw [TauCeti.mem_linearInvariants_iff]; intro w lam
  rw [SymmetricAlgebra.mapEquiv_symm, SymmetricAlgebra.mapEquiv_apply, ← AlgHom.comp_apply]
  have hcomp : (SymmetricAlgebra.lift (w • lam)).comp
      (SymmetricAlgebra.map K (IsKilling.cartanEquivDual H).symm.toLinearMap) =
      (SymmetricAlgebra.lift lam).comp (SymmetricAlgebra.map K
        ((IsKilling.cartanEquivDual H).symm.toLinearMap ∘ₗ
          P.weylGroupCorootRep.dual (Subgroup.equivOp _ w))) := by
    refine SymmetricAlgebra.algHom_ext <| LinearMap.ext fun mu ↦ ?_
    change SymmetricAlgebra.lift (w • lam)
        (SymmetricAlgebra.map K (IsKilling.cartanEquivDual H).symm.toLinearMap
          (SymmetricAlgebra.ι K _ mu)) =
      SymmetricAlgebra.lift lam (SymmetricAlgebra.map K
        ((IsKilling.cartanEquivDual H).symm.toLinearMap ∘ₗ
          P.weylGroupCorootRep.dual (Subgroup.equivOp _ w)) (SymmetricAlgebra.ι K _ mu))
    rw [SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.map_apply_ι,
      SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    have h1 := TauCeti.invForm_weylGroup_smul_left w lam mu
    rw [TauCeti.invForm_apply_apply, TauCeti.invForm_apply_apply] at h1
    change (w • lam) ((IsKilling.cartanEquivDual H).symm mu) =
      lam ((IsKilling.cartanEquivDual H).symm (P.weylGroupCorootRep.dual (Subgroup.equivOp _ w) mu))
    rw [h1]; congr 2; ext x
    have hinv : (Subgroup.equivOp P.weylGroup w)⁻¹ = Subgroup.equivOp P.weylGroup w⁻¹ := rfl
    rw [Representation.dual_apply, Module.Dual.transpose_apply, hinv]
    exact RootPairing.Equiv.toLinearMap_weightEquiv (w⁻¹ : P.Aut) mu x
  rw [DFunLike.congr_fun hcomp p, AlgHom.comp_apply, ← SymmetricAlgebra.map_comp_map,
    AlgHom.comp_apply]
  have hfix : SymmetricAlgebra.map K (P.weylGroupCorootRep.dual (Subgroup.equivOp _ w)) p = p := by
    rw [← Representation.symmetricAlgebra_apply]
    exact (P.weylGroupCorootRep.dual.mem_symmetricAlgebraInvariants p).mp hp _
  rw [hfix]

/-- The unique coadjoint-invariant lift `Ĩ_a ∈ S(Dual K L)^L` of `b.chevalleyGenerator a` obtained
via Chevalley's restriction theorem (`LieSubalgebra.lieChevalleyRestrictionIso`). -/
noncomputable def chevalleyLift (a : ι) : SymmetricAlgebra K (Dual K L) :=
  let := b.isCartanSubalgebra; let := b.isTriangularizable
  TauCeti.killingSymmetricEquiv K L ((H.lieChevalleyRestrictionIso).symm
    ⟨(SymmetricAlgebra.mapEquiv K (IsKilling.cartanEquivDual H)).symm
      (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)),
      map_cartanEquivDual_symm_mem_linearInvariants (b.chevalleyGenerator a).2⟩ :
    SymmetricAlgebra K L)

/-- Each `b.chevalleyLift a` lies in `S(Dual K L)^L`. -/
theorem chevalleyLift_mem_lieInvariants (a : ι) :
    b.chevalleyLift a ∈ TauCeti.SymmetricAlgebra.lieInvariants K L (Dual K L) := by
  let := b.isCartanSubalgebra; let := b.isTriangularizable
  rw [chevalleyLift, TauCeti.killingSymmetricEquiv_mem_lieInvariants_iff]
  exact ((H.lieChevalleyRestrictionIso).symm _).2

/-- Each `b.chevalleyLift a` is homogeneous of degree `b.chevalleyDegree a`. -/
theorem chevalleyLift_mem_homogeneousSubmodule (a : ι) :
    b.chevalleyLift a ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Dual K L) (b.chevalleyDegree a) := by
  let := b.isCartanSubalgebra; let := b.isTriangularizable
  rw [chevalleyLift, TauCeti.killingSymmetricEquiv_apply]
  apply SymmetricAlgebra.map_mem_homogeneousSubmodule
  rw [← H.lieChevalleyRestrictionIso_mem_homogeneousSubmodule_iff, AlgEquiv.apply_symm_apply]
  change (SymmetricAlgebra.mapEquiv K (IsKilling.cartanEquivDual H)).symm
      (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)) ∈ _
  rw [SymmetricAlgebra.mapEquiv_symm, SymmetricAlgebra.mapEquiv_apply]
  exact SymmetricAlgebra.map_mem_homogeneousSubmodule _
    (b.chevalleyGenerator_mem_homogeneousSubmodule a)

/-- Restricting `b.chevalleyLift a` along `H ↪ L` recovers `b.chevalleyGenerator a`. -/
theorem map_incl_dualMap_chevalleyLift [H.IsCartanSubalgebra] (a : ι) :
    SymmetricAlgebra.map K H.incl.toLinearMap.dualMap (b.chevalleyLift a) =
      (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)) := by
  let := b.isTriangularizable
  have h := TauCeti.map_dualMap_killingSymmetricEquiv (H := H)
    ((H.lieChevalleyRestrictionIso).symm
      ⟨(SymmetricAlgebra.mapEquiv K (IsKilling.cartanEquivDual H)).symm
        (b.chevalleyGenerator a : SymmetricAlgebra K (Dual K H)),
        map_cartanEquivDual_symm_mem_linearInvariants (b.chevalleyGenerator a).2⟩ :
      SymmetricAlgebra K L)
  change SymmetricAlgebra.map K H.incl.toLinearMap.dualMap (b.chevalleyLift a) = _ at h
  rw [h, LieSubalgebra.lieCartanRestriction_lieChevalleyRestrictionIso_symm_apply]
  change SymmetricAlgebra.map K (IsKilling.cartanEquivDual H).toLinearMap
    ((SymmetricAlgebra.mapEquiv K (IsKilling.cartanEquivDual H)).symm _) = _
  rw [← SymmetricAlgebra.mapEquiv_apply]; exact AlgEquiv.apply_symm_apply _ _

/-- Evaluation `Ĩ_a(z)` of the `a`-th Chevalley lift at `z : L`. -/
noncomputable def chevalleyLiftEval (a : ι) (z : L) : K :=
  SymmetricAlgebra.lift (Dual.eval K L z) (b.chevalleyLift a)

/-- Definitional formula for `chevalleyLiftEval`. -/
theorem chevalleyLiftEval_def (a : ι) (z : L) :
    b.chevalleyLiftEval a z = SymmetricAlgebra.lift (Dual.eval K L z) (b.chevalleyLift a) := by
  rw [chevalleyLiftEval]

/-- Homogeneity of `Ĩ_a`: `Ĩ_a(c • z) = c ^ d_a * Ĩ_a(z)`. -/
theorem chevalleyLiftEval_smul (a : ι) (c : K) (z : L) :
    b.chevalleyLiftEval a (c • z) = c ^ b.chevalleyDegree a * b.chevalleyLiftEval a z := by
  rw [chevalleyLiftEval_def, chevalleyLiftEval_def, map_smul,
    TauCeti.SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule K (Dual K L)
      (Dual.eval K L z) c (b.chevalleyLift_mem_homogeneousSubmodule a), smul_eq_mul]

/-- `Int(L)`-invariance of `Ĩ_a`: `Ĩ_a(g • z) = Ĩ_a(z)` for every `g ∈ Int(L)`. -/
theorem chevalleyLiftEval_smul_of_mem_intLieAlgebra [LieAlgebra ℚ L]
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ TauCeti.intLieAlgebra K L) (a : ι) (z : L) :
    b.chevalleyLiftEval a (g • z) = b.chevalleyLiftEval a z := by
  rw [chevalleyLiftEval_def, chevalleyLiftEval_def]
  exact TauCeti.SymmetricAlgebra.lift_eval_smul_of_mem_intLieAlgebra hg
    (b.chevalleyLift_mem_lieInvariants a) z

/-- `exp(ad X)`-invariance of `Ĩ_a` for every ad-nilpotent `X : L`. -/
theorem chevalleyLiftEval_expAd [LieAlgebra ℚ L]
    {X : L} (hX : IsNilpotent (ad K L X)) (a : ι) (z : L) :
    b.chevalleyLiftEval a (TauCeti.expAd X hX.exists_pow_apply_eq_zero z) =
      b.chevalleyLiftEval a z := by
  have hg := TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra (K := K) X hX
  have hsmul : LinearMap.GeneralLinearGroup.ofLinearEquiv
      (TauCeti.expAd X hX.exists_pow_apply_eq_zero).toLinearEquiv • z =
      TauCeti.expAd X hX.exists_pow_apply_eq_zero z := by simp
  rw [← hsmul, b.chevalleyLiftEval_smul_of_mem_intLieAlgebra hg a z]

/-- Invariance of `Ĩ_a` under the principal grading automorphisms `gradingAut`. -/
theorem chevalleyLiftEval_gradingAut (a : ι) (u : Kˣ) (z : L) :
    b.chevalleyLiftEval a (TauCeti.gradingAut b.isInternal_eigenspace_principalCoroot u z) =
      b.chevalleyLiftEval a z := by
  rw [chevalleyLiftEval_def, chevalleyLiftEval_def]
  exact TauCeti.SymmetricAlgebra.lift_eval_gradingAut_apply b.isInternal_eigenspace_principalCoroot
    (TauCeti.SymmetricAlgebra.mem_lieInvariants.mp (b.chevalleyLift_mem_lieInvariants a) _) u z

/-- On `H`, `Ĩ_a((x : L)) = I_a(x)` for every `x : H`. -/
@[simp]
theorem chevalleyLiftEval_coe (a : ι) (x : H) :
    b.chevalleyLiftEval a (x : L) = b.chevalleyEval a x := by
  let := b.isCartanSubalgebra; let := b.isTriangularizable
  rw [chevalleyLiftEval_def, b.chevalleyEval_def, ← b.map_incl_dualMap_chevalleyLift a]
  exact (DFunLike.congr_fun (SymmetricAlgebra.algHom_ext (LinearMap.ext fun _ ↦ by simp) :
    (SymmetricAlgebra.lift (Dual.eval K H x)).comp
      (SymmetricAlgebra.map K H.incl.toLinearMap.dualMap) =
    SymmetricAlgebra.lift (Dual.eval K L (x : L))) (b.chevalleyLift a)).symm

/-- **Principal-nilpotent invariance**: `Ĩ_a(b.principalF + x) = I_a(x)` for all `x ∈ H`. -/
@[simp]
theorem chevalleyLiftEval_principalF_add_coe (a : ι) (x : H) :
    b.chevalleyLiftEval a (b.principalF + (x : L)) = b.chevalleyEval a x := by
  obtain ⟨q, hq⟩ := SymmetricAlgebra.exists_polynomial_eval_eq_lift_add_smul
    (b.chevalleyLift a) (Dual.eval K L (x : L)) (Dual.eval K L b.principalF)
  have hq_eval : ∀ t : K,
      q.eval t = b.chevalleyLiftEval a (t • b.principalF + (x : L)) := fun t ↦ by
    rw [hq t, chevalleyLiftEval_def]; congr 1; rw [add_comm, ← map_smul, ← map_add]
  have hconst : ∀ t : K, t ≠ 0 → q.eval t = q.eval 1 := fun t ht ↦ by
    let u : Kˣ := Units.mk0 t⁻¹ (inv_ne_zero ht)
    have hf : b.principalF ∈ (ad K L (b.principalCoroot : L)).eigenspace ((-1 : ℤ) : K) :=
      b.principalGrade_def (-1) ▸ b.principalF_mem_principalGrade_neg_one
    have hx : (x : L) ∈ (ad K L (b.principalCoroot : L)).eigenspace ((0 : ℤ) : K) :=
      b.principalGrade_def 0 ▸ b.cartan_le_principalGrade_zero x.2
    have hgrad : TauCeti.gradingAut b.isInternal_eigenspace_principalCoroot u
        (b.principalF + (x : L)) = t • b.principalF + (x : L) := by
      rw [map_add, TauCeti.gradingAut_apply_of_mem _ u hf,
        TauCeti.gradingAut_apply_of_mem _ u hx]; simp [u]
    rw [hq_eval t, hq_eval 1, one_smul, ← hgrad, b.chevalleyLiftEval_gradingAut a u]
  have hpoly0 : q - Polynomial.C (q.eval 1) = 0 := by
    by_contra hne
    refine (Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton (0 : K)))
      ((Polynomial.roots (q - Polynomial.C (q.eval 1))).finite_toSet.subset fun t ht ↦ ?_)
    change t ∈ (q - Polynomial.C (q.eval 1)).roots
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hconst t (by simpa using ht.2), sub_self]
  have h01 := congrArg (Polynomial.eval 0) hpoly0
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, sub_eq_zero, hq_eval 0,
    hq_eval 1, one_smul, zero_smul, zero_add, b.chevalleyLiftEval_coe] at h01
  exact h01.symm

/-- Polynomial `F_a ∈ MvPolynomial ι K` obtained by restricting `Ĩ_a` to the shifted Kostant slice
`t ↦ F_pr - ρ^∨ + ∑ j, t_j • s_j`. -/
noncomputable def kostantSlicePoly (a : ι) : MvPolynomial ι K :=
  let BL := Module.finBasis K L
  MvPolynomial.aeval (fun k ↦
      MvPolynomial.C (BL.equivFun (b.principalF - (b.principalCoroot : L)) k) +
        ∑ j : ι, MvPolynomial.C (BL.equivFun (b.kostantSliceBasis j : L) k) * MvPolynomial.X j)
    (SymmetricAlgebra.equivMvPolynomial BL.dualBasis (b.chevalleyLift a))

/-- Evaluating `b.kostantSlicePoly a` at `t` computes `Ĩ_a(b.kostantSlicePoint t)`. -/
@[simp]
theorem eval_kostantSlicePoly (a : ι) (t : ι → K) :
    MvPolynomial.eval t (b.kostantSlicePoly a) = b.chevalleyLiftEval a (b.kostantSlicePoint t) := by
  rw [kostantSlicePoly, chevalleyLiftEval_def,
    (Module.finBasis K L).lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis,
    ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
    MvPolynomial.comp_aeval]
  congr 2; ext k; simp [kostantSlicePoint_def, map_add, map_sub, map_sum, map_smul, mul_comm]

/-- **Weighted degree bound on the Kostant slice**: each `b.kostantSlicePoly a` has weighted total
degree at most `b.chevalleyDegree a` with respect to `b.kostantSliceWeight`. -/
theorem weightedTotalDegree_kostantSlicePoly_le (a : ι) :
    (b.kostantSlicePoly a).weightedTotalDegree b.kostantSliceWeight ≤ b.chevalleyDegree a := by
  classical
  let BL := Module.finBasis K L
  let wOpt : Option ι → ℕ := fun o ↦ Option.casesOn o 1 b.kostantSliceWeight
  let substG : Fin (Module.finrank K L) → MvPolynomial (Option ι) K := fun k ↦
    MvPolynomial.C (BL.equivFun b.principalF k) -
      MvPolynomial.C (BL.equivFun (b.principalCoroot : L) k) * MvPolynomial.X none +
      ∑ j : ι, MvPolynomial.C (BL.equivFun (b.kostantSliceBasis j : L) k) *
        MvPolynomial.X (some j)
  let G : MvPolynomial (Option ι) K :=
    MvPolynomial.aeval substG (SymmetricAlgebra.equivMvPolynomial BL.dualBasis (b.chevalleyLift a))
  have hG_eval : ∀ x : Option ι → K, MvPolynomial.eval x G = b.chevalleyLiftEval a
      (b.principalF - x none • (b.principalCoroot : L) +
        ∑ j : ι, x (some j) • (b.kostantSliceBasis j : L)) := fun x ↦ by
    change MvPolynomial.eval x (MvPolynomial.aeval substG _) = _
    rw [chevalleyLiftEval_def, BL.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis,
      ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 2; ext k; simp [substG, map_add, map_sub, map_sum, map_smul, mul_comm]
  have hscale_eval : ∀ x : Option ι → K,
      MvPolynomial.eval (fun o ↦ (2 : K) ^ wOpt o * x o) G =
        (2 : K) ^ b.chevalleyDegree a * MvPolynomial.eval x G := fun x ↦ by
    let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
    have hf : b.principalF ∈ (ad K L (b.principalCoroot : L)).eigenspace ((-1 : ℤ) : K) :=
      b.principalGrade_def (-1) ▸ b.principalF_mem_principalGrade_neg_one
    have hρ : (b.principalCoroot : L) ∈ (ad K L (b.principalCoroot : L)).eigenspace ((0 : ℤ) : K) :=
      b.principalGrade_def 0 ▸ b.cartan_le_principalGrade_zero b.principalCoroot.2
    have hs_mem : ∀ j : ι, (b.kostantSliceBasis j : L) ∈
        (ad K L (b.principalCoroot : L)).eigenspace ((b.kostantExponent j : ℤ) : K) := fun j ↦
      b.principalGrade_def _ ▸ b.kostantSliceBasis_mem_principalGrade j
    have hgrad : (2 : K) • TauCeti.gradingAut b.isInternal_eigenspace_principalCoroot u
          (b.principalF - x none • (b.principalCoroot : L) +
            ∑ j : ι, x (some j) • (b.kostantSliceBasis j : L)) =
        b.principalF - ((2 : K) ^ wOpt none * x none) • (b.principalCoroot : L) +
          ∑ j : ι, ((2 : K) ^ wOpt (some j) * x (some j)) • (b.kostantSliceBasis j : L) := by
      rw [map_add, map_sub, map_sum, smul_add, smul_sub, Finset.smul_sum,
        TauCeti.gradingAut_apply_of_mem _ u hf, map_smul, TauCeti.gradingAut_apply_of_mem _ u hρ]
      congr 1
      · simp [u, wOpt, smul_smul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, TauCeti.gradingAut_apply_of_mem _ u (hs_mem j), smul_smul, smul_smul]
        congr 1
        simp only [u, wOpt, kostantSliceWeight_def, zpow_natCast, Units.val_pow_eq_pow_val,
          Units.val_mk0, pow_succ']
        ring
    rw [hG_eval, hG_eval, ← hgrad, b.chevalleyLiftEval_smul, b.chevalleyLiftEval_gradingAut]
  have hscale_poly :
      MvPolynomial.aeval (fun o ↦ MvPolynomial.C ((2 : K) ^ wOpt o) * MvPolynomial.X o) G =
        MvPolynomial.C ((2 : K) ^ b.chevalleyDegree a) * G := MvPolynomial.funext fun x ↦ by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      MvPolynomial.aeval_eq_eval]
    rw [show (fun o ↦ MvPolynomial.aeval x (MvPolynomial.C ((2 : K) ^ wOpt o) * MvPolynomial.X o)) =
        fun o ↦ (2 : K) ^ wOpt o * x o by ext o; simp,
      hscale_eval x, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.aeval_eq_eval]
  have hinj_two : Function.Injective ((2 : K) ^ · : ℕ → K) := fun _ _ hmn ↦
    Nat.pow_right_injective (by decide : 1 < 2) (Nat.cast_injective (R := K) (by simpa using hmn))
  have hG_hom := MvPolynomial.isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq hinj_two hscale_poly
  let spec : Option ι → MvPolynomial ι K := fun o ↦ Option.casesOn o 1 MvPolynomial.X
  have hFG : b.kostantSlicePoly a = MvPolynomial.aeval spec G := by
    rw [kostantSlicePoly]; change _ = MvPolynomial.aeval spec (MvPolynomial.aeval substG _)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2; ext k; simp [substG, spec, BL, sub_eq_add_neg]
  rw [← MvPolynomial.mem_weightFiltration_iff_weightedTotalDegree_le (R := K), hFG]
  refine MvPolynomial.aeval_mem_weightFiltration (d := wOpt) (fun o ↦ ?_)
    (MvPolynomial.mem_weightFiltration_iff.mpr fun _ hu ↦
      (hG_hom (MvPolynomial.mem_support_iff.mp hu)).le)
  cases o with
  | none => exact MvPolynomial.one_mem_weightFiltration_one K b.kostantSliceWeight
  | some j => exact MvPolynomial.X_mem_weightFiltration j

end ChevalleyLifts

end LieAlgebra.Basis
