module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.CominusculePeel
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.DoubleFlagCriterion

import TauCeti.Algebra.AlgebraicGroup.Chevalley.Geck.Basic
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Contact Parabolic Obstruction and Root-Count Helpers for Exceptional Types

This module supplies the positive-root cardinality filter, simply-laced parabolic height formulas,
and the uniform adjoint-trace rational-invariant obstruction for simply-laced contact parabolics
(`E₆(2)`, `E₇(1)`, `E₈(8)`), settled simultaneously without case splits on Chevalley
structure-constant signs.

## Main declarations

- `not_isLieSphericalDoubleFlag_of_posIdx_filter_card`: non-sphericity criterion from a
  positive-root parametrization whose Levi count satisfies `2 * |{k | p k}| + rank < |Φ⁺|`.
- `parabolicHeight_compl_singleton_of_isSimplyLaced`, `parabolicHeight_empty_of_isSimplyLaced`,
  `parabolicHeight_compl_pair_of_isSimplyLaced`: simply-laced parabolic height formulas in terms
  of coroot coordinates.
- `not_isLieSphericalDoubleFlag_of_simplyLaced_contact`: uniform adjoint-trace rational invariant
  obstruction for a simply-laced contact parabolic `P_θ` (`J = {i₀}ᶜ`, where the highest root `θ`
  equals the fundamental weight `ω_{i₀}` and `θ = α_{i₀} + β` for a root `β`).
-/

public section

open scoped Matrix TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType

universe u

section RootCountHelper

private lemma reflectionPerm_self_invol {t : DynkinType} {ht : t.Valid} (γ : Fin t.numRoots) :
    (t.simplyConnectedRootDatum ht).reflectionPerm
      ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
      ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) = γ :=
  (t.simplyConnectedRootDatum ht).root.injective (by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg])

/-- Over a characteristic-zero field `K`, if an injective positive-root parametrization
`posIdx : Fin m → Fin t.numRoots` covers all positive roots (`2 * m = t.numRoots`) and every Levi
positive root satisfies a decidable predicate `p` with `2 * |{k | p k}| + rank < m`, then `J` is
not Lie-spherical. -/
theorem not_isLieSphericalDoubleFlag_of_posIdx_filter_card
    (t : DynkinType) (ht : t.Valid) (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) {m : ℕ} (posIdx : Fin m → Fin t.numRoots)
    (hinj : Function.Injective posIdx) (hm : 2 * m = t.numRoots)
    (hpos : ∀ k : Fin m, (t.rationalBase ht).IsPos (posIdx k))
    (p : Fin m → Prop) [DecidablePred p]
    (hp : ∀ k : Fin m,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root (posIdx k)) = 0 → p k)
    (hcard : 2 * (Finset.univ.filter p).card + t.rank < m) :
    ¬ t.IsLieSphericalDoubleFlag ht K J := by
  let neg (γ : Fin t.numRoots) : Fin t.numRoots :=
    (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
  have hpos_card : (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).ncard = m := by
    have h2 := t.two_mul_ncard_posRoots ht
    omega
  have hrange_sub :
      Set.range posIdx ⊆ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    rintro _ ⟨k, rfl⟩
    exact (mem_posRoots _ _ _).mpr (hpos k)
  have hrange_eq :
      Set.range posIdx = posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
    Set.eq_of_subset_of_ncard_le hrange_sub (by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin, hpos_card])
      (Set.toFinite _)
  let negPos : Fin m → Fin t.numRoots := fun k ↦ neg (posIdx k)
  have hnegPos_inj : Function.Injective negPos := fun a b hab ↦ by
    have h1 := congrArg neg hab
    have h2 : posIdx a = posIdx b := by
      simpa only [negPos, neg, reflectionPerm_self_invol] using h1
    exact hinj h2
  have hpar_sub : t.parabolicRootSet ht J ⊆
      Set.range posIdx ∪
        negPos '' ((Finset.univ.filter p : Finset (Fin m)) : Set (Fin m)) := by
    intro γ hγ
    have hge : 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
      (t.mem_parabolicRootSet_iff ht J).mp hγ
    by_cases hγpos : (t.rationalBase ht).IsPos γ
    · exact Or.inl (hrange_eq.symm ▸ (mem_posRoots _ _ _).mpr hγpos)
    · right
      have hneg_pos : (t.rationalBase ht).IsPos (neg γ) := by
        have h' : (t.rationalBase ht).IsPos
            ((t.rationalRootSystem ht).reflectionPerm γ γ) :=
          (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) γ).resolve_left hγpos
        simpa only [neg, reflectionPerm_rationalRootSystem] using h'
      have hmem : neg γ ∈ Set.range posIdx :=
        hrange_eq.symm ▸ (mem_posRoots _ _ _).mpr hneg_pos
      obtain ⟨k, hk⟩ := hmem
      have hk_nn : 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root (posIdx k)) :=
        t.parabolicHeight_root_nonneg_of_isPos ht J (hpos k)
      have hk_le : t.parabolicHeight ht J ((t.rationalRootSystem ht).root (posIdx k)) ≤ 0 := by
        rw [hk, show t.parabolicHeight ht J ((t.rationalRootSystem ht).root (neg γ)) =
            -t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) from
            t.parabolicHeight_root_reflectionPerm_self ht J γ]
        exact neg_nonpos.mpr hge
      have hk0 : t.parabolicHeight ht J ((t.rationalRootSystem ht).root (posIdx k)) = 0 :=
        le_antisymm hk_le hk_nn
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp k hk0⟩), ?_⟩
      change neg (posIdx k) = γ
      rw [hk]
      exact reflectionPerm_self_invol γ
  have hpar_le : (t.parabolicRootSet ht J).ncard ≤ m + (Finset.univ.filter p).card := by
    calc (t.parabolicRootSet ht J).ncard
        ≤ (Set.range posIdx ∪
            negPos '' ((Finset.univ.filter p : Finset (Fin m)) : Set (Fin m))).ncard :=
          Set.ncard_le_ncard hpar_sub (Set.toFinite _)
      _ ≤ (Set.range posIdx).ncard +
            (negPos '' ((Finset.univ.filter p : Finset (Fin m)) : Set (Fin m))).ncard :=
          Set.ncard_union_le _ _
      _ = m + (Finset.univ.filter p).card := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin,
            Set.ncard_image_of_injective _ hnegPos_inj, Set.ncard_coe_finset]
  have hlevi_le : (t.leviPosRootSet ht J).ncard ≤ (Finset.univ.filter p).card := by
    have hpar_eq := t.ncard_parabolicRootSet ht J
    omega
  intro hsph
  have hb :=
    t.ncard_posRoots_le_two_mul_ncard_leviPosRootSet_add_rank_of_isLieSphericalDoubleFlag
      ht K hsph
  omega

private lemma rationalRootSystem_root_eq_sum_coroot_smul_simpleIndex
    {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced) (γ : Fin t.numRoots) :
    (t.rationalRootSystem ht).root γ =
      ∑ i : Fin t.rank, (((t.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ) •
        (t.rationalRootSystem ht).root (t.simpleIndex ht i) := by
  have hZ := t.root_eq_sum_coroot_smul_root_simpleIndex ht hs γ
  ext k
  have hk := congrFun hZ k
  simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
    root_rationalRootSystem] at hk ⊢
  exact_mod_cast hk

/-- In a simply-laced type, `parabolicHeight ({i₀}ᶜ)` of a root equals its `i₀`-th coroot
coordinate. -/
theorem parabolicHeight_compl_singleton_of_isSimplyLaced
    {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (i₀ : Fin t.rank) (γ : Fin t.numRoots) :
    t.parabolicHeight ht ({i₀}ᶜ) ((t.rationalRootSystem ht).root γ) =
      (((t.simplyConnectedRootDatum ht).coroot γ i₀ : ℤ) : ℚ) := by
  rw [rationalRootSystem_root_eq_sum_coroot_smul_simpleIndex (ht := ht) hs γ,
    map_sum, Finset.sum_eq_single i₀]
  · rw [map_smul, smul_eq_mul,
      t.parabolicHeight_root_simpleIndex_of_notMem ht
        (Set.notMem_compl_iff.mpr (Set.mem_singleton i₀)), mul_one]
  · intro i _ hne
    rw [map_smul, smul_eq_mul,
      t.parabolicHeight_root_simpleIndex_of_mem ht (Set.mem_compl hne), mul_zero]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- In a simply-laced type, `parabolicHeight ∅` of a root equals the sum of its coroot
coordinates. -/
theorem parabolicHeight_empty_of_isSimplyLaced
    {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced) (γ : Fin t.numRoots) :
    t.parabolicHeight ht ∅ ((t.rationalRootSystem ht).root γ) =
      ∑ i : Fin t.rank, (((t.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ) := by
  rw [rationalRootSystem_root_eq_sum_coroot_smul_simpleIndex (ht := ht) hs γ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul,
    t.parabolicHeight_root_simpleIndex_of_notMem ht (Set.notMem_empty i), mul_one]

/-- In a simply-laced type, `parabolicHeight ({i₀, i₁}ᶜ)` (for `i₀ ≠ i₁`) equals the sum of the
`i₀`-th and `i₁`-th coroot coordinates. -/
theorem parabolicHeight_compl_pair_of_isSimplyLaced
    {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    {i₀ i₁ : Fin t.rank} (hne : i₀ ≠ i₁) (γ : Fin t.numRoots) :
    t.parabolicHeight ht ({i₀, i₁}ᶜ) ((t.rationalRootSystem ht).root γ) =
      (((t.simplyConnectedRootDatum ht).coroot γ i₀ : ℤ) : ℚ) +
        (((t.simplyConnectedRootDatum ht).coroot γ i₁ : ℤ) : ℚ) := by
  rw [rationalRootSystem_root_eq_sum_coroot_smul_simpleIndex (ht := ht) hs γ, map_sum]
  have hsplit : ∀ i ∈ (Finset.univ : Finset (Fin t.rank)),
      t.parabolicHeight ht ({i₀, i₁}ᶜ)
          ((((t.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ) •
            (t.rationalRootSystem ht).root (t.simpleIndex ht i)) =
        (if i = i₀ then (((t.simplyConnectedRootDatum ht).coroot γ i₀ : ℤ) : ℚ) else 0) +
        (if i = i₁ then (((t.simplyConnectedRootDatum ht).coroot γ i₁ : ℤ) : ℚ) else 0) := by
    intro i _
    rw [map_smul, smul_eq_mul]
    by_cases h0 : i = i₀
    · subst h0
      have hnot : i ∉ ({i, i₁}ᶜ : Set (Fin t.rank)) := by simp
      rw [t.parabolicHeight_root_simpleIndex_of_notMem ht hnot, mul_one]
      simp only [↓reduceIte, hne, add_zero]
    · by_cases h1 : i = i₁
      · subst h1
        have hnot : i ∉ ({i₀, i}ᶜ : Set (Fin t.rank)) := by simp
        rw [t.parabolicHeight_root_simpleIndex_of_notMem ht hnot, mul_one]
        simp only [h0, ↓reduceIte, zero_add]
      · have hmem : i ∈ ({i₀, i₁}ᶜ : Set (Fin t.rank)) := by simp [h0, h1]
        rw [t.parabolicHeight_root_simpleIndex_of_mem ht hmem, mul_zero]
        simp only [h0, h1, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end RootCountHelper

section ContactObstruction

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma tmul_eq_smul_one_tmul {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (a : K) (v : t.lieAlgebra ht) :
    a ⊗ₜ[ℚ] v = a • ((1 : K) ⊗ₜ[ℚ] v) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma tmul_rat_smul {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (q : ℚ) (v : t.lieAlgebra ht) :
    (1 : K) ⊗ₜ[ℚ] (q • v) = (algebraMap ℚ K q) • ((1 : K) ⊗ₜ[ℚ] v) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, tmul_eq_smul_one_tmul]

private lemma tmul_int_smul {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (n : ℤ) (v : t.lieAlgebra ht) :
    (1 : K) ⊗ₜ[ℚ] (n • v) = (n : K) • ((1 : K) ⊗ₜ[ℚ] v) := by
  rw [← Int.cast_smul_eq_zsmul ℚ, tmul_rat_smul, map_intCast]

/-- The Cartan coroot `h_γ` of a root `γ` inside `t.lieAlgebra ht`. -/
private noncomputable def corootElem {t : DynkinType} {ht : t.Valid} (γ : Fin t.numRoots) :
    t.lieAlgebra ht :=
  ((LieAlgebra.IsKilling.coroot (t.rootEquiv ht γ :
      LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
      t.cartanSubalgebra ht) : t.lieAlgebra ht)

private theorem lie_corootElem_chevalleySystem {t : DynkinType} {ht : t.Valid}
    (γ δ : Fin t.numRoots) :
    ⁅corootElem (ht := ht) γ, t.chevalleySystem ht δ⁆ =
      (((t.simplyConnectedRootDatum ht).pairing δ γ : ℤ) : ℚ) • t.chevalleySystem ht δ := by
  rw [corootElem, t.coroot_rootEquiv_eq_sum_h ht γ, sum_lie]
  have hterm : ∀ i : Fin t.rank,
      ⁅(((t.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ) • (t.lieBasis ht).h i,
        t.chevalleySystem ht δ⁆ =
      ((((t.simplyConnectedRootDatum ht).root δ i *
          (t.simplyConnectedRootDatum ht).coroot γ i : ℤ) : ℚ)) • t.chevalleySystem ht δ := by
    intro i
    rw [smul_lie, t.lie_lieBasis_h_chevalleySystem ht δ i, smul_smul, Int.cast_mul, mul_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul]
  congr 1
  rw [← RootPairing.root_coroot_eq_pairing, toLinearMap_simplyConnectedRootDatum, dotProduct,
    Int.cast_sum]

/-- Trace bilinear form `B(x, y) = tr(M(x) M(y))` induced by `D.matrixRep K`. -/
private noncomputable def traceForm {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y : K ⊗[ℚ] t.lieAlgebra ht) : K :=
  Matrix.trace (D.matrixRep K x * D.matrixRep K y)

private theorem traceForm_comm {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K x y = traceForm D K y x :=
  Matrix.trace_mul_comm _ _

private theorem traceForm_add_right {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y z : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K x (y + z) = traceForm D K x y + traceForm D K x z := by
  simp only [traceForm, map_add, mul_add, Matrix.trace_add]

private theorem traceForm_sub_left {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y z : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K (x - y) z = traceForm D K x z - traceForm D K y z := by
  simp only [traceForm, map_sub, sub_mul, Matrix.trace_sub]

private theorem traceForm_sub_right {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y z : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K x (y - z) = traceForm D K x y - traceForm D K x z := by
  simp only [traceForm, map_sub, mul_sub, Matrix.trace_sub]

private theorem traceForm_smul_left {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (a : K) (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K (a • x) y = a * traceForm D K x y := by
  simp only [traceForm, map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

private theorem traceForm_smul_right {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (a : K) (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K x (a • y) = a * traceForm D K x y := by
  simp only [traceForm, map_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

private theorem traceForm_neg_left {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K (-x) y = -traceForm D K x y := by
  simp only [traceForm, map_neg, neg_mul, Matrix.trace_neg]

private theorem traceForm_lie_left {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (x y z : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K ⁅x, y⁆ z = traceForm D K x ⁅y, z⁆ := by
  simp only [traceForm, LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm (D.matrixRep K y), Matrix.mul_assoc]

private theorem traceForm_adjointActionGL {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : D.points K) (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    traceForm D K (D.adjointActionGL K g • x) (D.adjointActionGL K g • y) = traceForm D K x y := by
  simp only [traceForm, D.matrixRep_adjointActionGL K]
  set G : Matrix (Fin D.dim) (Fin D.dim) K := (g : GL (Fin D.dim) K).val
  set Gi : Matrix (Fin D.dim) (Fin D.dim) K := ((g⁻¹ : D.points K) : GL (Fin D.dim) K).val
  have hGiG : Gi * G = 1 := by
    have h1 : ((g⁻¹ * g : D.points K) : GL (Fin D.dim) K).val = 1 := by simp
    simpa only [Subgroup.coe_mul, Units.val_mul] using h1
  calc Matrix.trace (G * D.matrixRep K x * Gi * (G * D.matrixRep K y * Gi))
      = Matrix.trace (G * (D.matrixRep K x * (Gi * G) * D.matrixRep K y) * Gi) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Gi * G * (D.matrixRep K x * (Gi * G) * D.matrixRep K y)) := by
          rw [Matrix.trace_mul_cycle G _ Gi]
    _ = Matrix.trace (D.matrixRep K x * D.matrixRep K y) := by
          rw [hGiG, Matrix.mul_one, Matrix.one_mul]

private theorem traceForm_chevalleySystem_eq_zero_of_add_ne_zero
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] {γ δ : Fin t.numRoots}
    (hne : (t.simplyConnectedRootDatum ht).root γ + (t.simplyConnectedRootDatum ht).root δ ≠ 0) :
    traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) = 0 := by
  have hex : ∃ j : Fin t.rank,
      (t.simplyConnectedRootDatum ht).root γ j + (t.simplyConnectedRootDatum ht).root δ j ≠ 0 := by
    by_contra h
    exact hne (funext fun j ↦ by
      by_contra hj
      exact h ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hex
  have h1 : (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : K) *
      traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) =
      -((((t.simplyConnectedRootDatum ht).root δ j : ℤ) : K) *
        traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
          ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ)) := by
    have hl : ⁅(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ⁆ =
        (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : K) •
          ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t.lie_lieBasis_h_chevalleySystem ht γ j,
        tmul_rat_smul, map_intCast]
    have hr : ⁅(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ⁆ =
        (((t.simplyConnectedRootDatum ht).root δ j : ℤ) : K) •
          ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t.lie_lieBasis_h_chevalleySystem ht δ j,
        tmul_rat_smul, map_intCast]
    calc (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : K) *
            traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
              ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ)
        = traceForm D K ⁅(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j,
            (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ⁆
            ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) := by
            rw [hl, traceForm_smul_left]
      _ = -traceForm D K ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ,
            (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j⁆
            ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) := by
            rw [← lie_skew, traceForm_neg_left]
      _ = -traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
            ⁅(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ⁆ := by
            rw [traceForm_lie_left]
      _ = -((((t.simplyConnectedRootDatum ht).root δ j : ℤ) : K) *
            traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
              ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ)) := by
            rw [hr, traceForm_smul_right]
  have hsum : ((((t.simplyConnectedRootDatum ht).root γ j +
      (t.simplyConnectedRootDatum ht).root δ j : ℤ) : K)) *
      traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) = 0 := by
    rw [Int.cast_add, add_mul, h1, neg_add_cancel]
  exact (mul_eq_zero.mp hsum).resolve_left (Int.cast_ne_zero.mpr hj)

private theorem traceForm_chevalleySystem_corootElem_eq_zero
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (γ δ : Fin t.numRoots) :
    traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ) = 0 := by
  have h1 : (2 : K) * traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ) = 0 := by
    have hbr : ⁅(1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ,
        (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ⁆ =
        (2 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_corootElem_chevalleySystem,
        RootPairing.pairing_same, Int.cast_ofNat, tmul_rat_smul, map_ofNat]
    have hcomm : ⁅(1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ,
        (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ⁆ = 0 := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
      have h0 : ⁅corootElem (ht := ht) γ, corootElem (ht := ht) δ⁆ = 0 := by
        rw [corootElem, corootElem]
        have hc : ⁅(LieAlgebra.IsKilling.coroot (t.rootEquiv ht γ :
            LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
            t.cartanSubalgebra ht),
          (LieAlgebra.IsKilling.coroot (t.rootEquiv ht δ :
            LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
            t.cartanSubalgebra ht)⁆ = 0 :=
          LieModule.IsTrivial.trivial _ _
        exact congrArg Subtype.val hc
      rw [h0, TensorProduct.tmul_zero]
    calc (2 : K) * traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
            ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ)
        = traceForm D K ⁅(1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ,
            (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ⁆
            ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ) := by
            rw [hbr, traceForm_smul_left]
      _ = -traceForm D K ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ,
            (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ⁆
            ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ) := by
            rw [← lie_skew, traceForm_neg_left]
      _ = -traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
            ⁅(1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ,
              (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ⁆ := by
            rw [traceForm_lie_left]
      _ = 0 := by
            rw [hcomm, traceForm, map_zero, mul_zero, Matrix.trace_zero, neg_zero]
  exact (mul_eq_zero.mp h1).resolve_left (by norm_num)

private theorem traceForm_corootElem_corootElem_eq
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (γ δ : Fin t.numRoots) :
    traceForm D K ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ)
      ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ) =
      (((t.simplyConnectedRootDatum ht).pairing γ δ : ℤ) : K) *
        traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
          ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
            ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) := by
  let negγ := (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
  have h1 : (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ =
      ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht negγ⁆ := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      t.lie_chevalleySystem_reflectionPerm_self ht γ, corootElem]
  have h2 : ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht negγ,
      (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) δ⁆ =
      (((t.simplyConnectedRootDatum ht).pairing γ δ : ℤ) : K) •
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht negγ) := by
    rw [← lie_skew, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      lie_corootElem_chevalleySystem]
    have hp : (t.simplyConnectedRootDatum ht).pairing negγ δ =
        -(t.simplyConnectedRootDatum ht).pairing γ δ := by
      simp [negγ]
    rw [hp, Int.cast_neg, neg_smul, TensorProduct.tmul_neg, neg_neg, tmul_rat_smul, map_intCast]
  rw [h1, traceForm_lie_left, h2, traceForm_smul_right]

private theorem traceForm_chevalleySystem_neg_ne_zero
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [CharZero K] (θ : Fin t.numRoots) :
    traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)
      ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ)) ≠ 0 := by
  let d : Fin D.dim → ℤ := fun r ↦
    ∑ i : Fin t.rank, (t.simplyConnectedRootDatum ht).coroot θ i * D.weight r i
  have hmatRat : D.matrixRepRat (corootElem (ht := ht) θ) =
      Matrix.diagonal (fun r ↦ (d r : ℚ)) := by
    rw [corootElem, t.coroot_rootEquiv_eq_sum_h ht θ, map_sum]
    ext r s
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, D.matrixRepRat_h,
      Matrix.diagonal_apply, d, Int.cast_sum, Int.cast_mul]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
    · simp only [hrs, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hd_ne : ∃ r : Fin D.dim, d r ≠ 0 := by
    by_contra hall
    have hzero : D.matrixRepRat (corootElem (ht := ht) θ) = 0 := by
      rw [hmatRat]
      ext r s
      have hr : d r = 0 := by by_contra h; exact hall ⟨r, h⟩
      simp [Matrix.diagonal_apply, hr]
    have hcor0 : corootElem (ht := ht) θ = 0 :=
      D.matrixRepRat_injective (hzero.trans (map_zero _).symm)
    exact (t.isSl2Triple_chevalleySystem ht θ).h_ne_zero hcor0
  have hsum_pos : (0 : ℤ) < ∑ r : Fin D.dim, d r * d r := by
    obtain ⟨r₀, hr₀⟩ := hd_ne
    have hpos0 : 0 < d r₀ * d r₀ := mul_self_pos.mpr hr₀
    have hle : d r₀ * d r₀ ≤ ∑ r : Fin D.dim, d r * d r :=
      Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (d r)) (Finset.mem_univ r₀)
    omega
  have hhh : traceForm D K ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) θ)
      ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) θ) =
      ((∑ r : Fin D.dim, d r * d r : ℤ) : K) := by
    rw [traceForm, D.matrixRep_tmul, one_smul, hmatRat]
    have hmap : (Matrix.diagonal (fun r : Fin D.dim ↦ (d r : ℚ))).map (algebraMap ℚ K) =
        Matrix.diagonal (fun r : Fin D.dim ↦ (d r : K)) := by
      ext r s
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs]
    rw [hmap, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Int.cast_mul]
  have h2 : traceForm D K ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) θ)
      ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) θ) =
      (2 : K) * traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ)) := by
    simpa [RootPairing.pairing_same] using traceForm_corootElem_corootElem_eq D K θ θ
  intro hzero
  rw [hzero, mul_zero] at h2
  rw [h2] at hhh
  exact (Int.cast_ne_zero.mpr (ne_of_gt hsum_pos)) hhh.symm

/-- Every torus point `D.torusPoints K τ` scales `1 ⊗ₜ e_γ` by
`torusCharacter τ (coordinateRoot γ)`. -/
private theorem adjointActionGL_torusPoints_chevalleySystem
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (γ : Fin t.numRoots) (τ : Fin t.rank → Kˣ) :
    D.adjointActionGL K (D.torusPoints K τ) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      (torusCharacter τ (D.coordinateRoot γ) : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
  apply D.matrixRep_injective K
  rw [D.matrixRep_adjointActionGL K, map_smul]
  have hT : ((D.torusPoints K τ : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
      Matrix.diagonal (fun r ↦ (torusCharacter τ (D.coordinateWeight r) : K)) := by
    ext r s
    rw [D.coe_torusPoints K τ, kostantTorusMatrix_apply, diagGL_apply, Matrix.diagonal_apply]
  have hTi : (((D.torusPoints K τ)⁻¹ : D.points K) : GL (Fin D.dim) K).val =
      Matrix.diagonal (fun r ↦ ((torusCharacter τ (D.coordinateWeight r))⁻¹ : K)) := by
    have hinv : (D.torusPoints K τ)⁻¹ = D.torusPoints K (fun i ↦ (τ i)⁻¹) := by
      rw [← map_inv]; rfl
    rw [hinv]
    ext r s
    rw [D.coe_torusPoints K _, kostantTorusMatrix_apply, diagGL_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have hchar : torusCharacter (fun i ↦ (τ i)⁻¹) (D.coordinateWeight r) =
          (torusCharacter τ (D.coordinateWeight r))⁻¹ := by
        simp only [torusCharacter_def, inv_zpow, Finset.prod_inv_distrib]
      rw [hchar, Units.val_inv_eq_inv_val]
    · simp [hrs]
  rw [hT, hTi]
  ext r s
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hrs : D.weight r - D.weight s = (t.simplyConnectedRootDatum ht).root γ
  · have hcw : D.coordinateWeight r - D.coordinateWeight s = D.coordinateRoot γ := by
      have hsub :
          (⟨D.weight r, D.weight_mem_weightLattice r⟩ : D.weightLattice) -
            ⟨D.weight s, D.weight_mem_weightLattice s⟩ =
            ⟨(t.simplyConnectedRootDatum ht).root γ, D.root_mem_weightLattice γ⟩ :=
        Subtype.ext hrs
      have hrepr := congrArg D.weightLatticeBasis.repr hsub
      rw [map_sub] at hrepr
      ext i
      rw [Pi.sub_apply, D.coordinateWeight_def r, D.coordinateWeight_def s, D.coordinateRoot_def γ]
      exact congrFun (congrArg DFunLike.coe hrepr) i
    have hprod : (torusCharacter τ (D.coordinateWeight r) : K) *
        ((torusCharacter τ (D.coordinateWeight s))⁻¹ : K) =
        (torusCharacter τ (D.coordinateRoot γ) : K) := by
      rw [← hcw, torusCharacter_sub, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    calc (torusCharacter τ (D.coordinateWeight r) : K) *
            D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s *
            ((torusCharacter τ (D.coordinateWeight s))⁻¹ : K)
        = ((torusCharacter τ (D.coordinateWeight r) : K) *
            ((torusCharacter τ (D.coordinateWeight s))⁻¹ : K)) *
            D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s := by ring
      _ = (torusCharacter τ (D.coordinateRoot γ) : K) *
            D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s := by rw [hprod]
  · rw [D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ hrs, mul_zero, zero_mul,
      mul_zero]

/-- The `sl₂` root-exponential formula `exp(u ad e_{-γ})(e_γ) = e_γ - u h_γ - u² e_{-γ}`. -/
private theorem rootExpGL_neg_apply_self {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (γ : Fin t.numRoots) (u : K) :
    t.rootExpGL ht K ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) u •
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ -
        u • ((1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ) -
        (u ^ 2) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) := by
  let L := K ⊗[ℚ] t.lieAlgebra ht
  let instRat : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  let negγ := (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
  let eγ : L := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ
  let eneg : L := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht negγ
  let hγ : L := (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ
  have hbr1 : ⁅u ⊗ₜ[ℚ] t.chevalleySystem ht negγ, eγ⁆ = -(u • hγ) := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, ← lie_skew,
      t.lie_chevalleySystem_reflectionPerm_self ht γ, TensorProduct.tmul_neg]
    exact congrArg Neg.neg (tmul_eq_smul_one_tmul K u (corootElem (ht := ht) γ))
  have hbr2 : ⁅u ⊗ₜ[ℚ] t.chevalleySystem ht negγ, -(u • hγ)⁆ = -(2 * u ^ 2) • eneg := by
    rw [lie_neg, lie_smul, LieAlgebra.ExtendScalars.bracket_tmul, mul_one, ← lie_skew,
      lie_corootElem_chevalleySystem]
    have hp : (t.simplyConnectedRootDatum ht).pairing negγ γ = -2 := by
      simp [negγ, RootPairing.pairing_same]
    rw [hp, Int.cast_neg, Int.cast_ofNat, neg_smul, neg_neg]
    have hsm : u ⊗ₜ[ℚ] ((2 : ℚ) • t.chevalleySystem ht negγ) = (2 * u) • eneg := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, map_ofNat, tmul_eq_smul_one_tmul]
    rw [hsm, smul_smul, ← neg_smul]
    congr 1; ring
  have hbr3 : ⁅u ⊗ₜ[ℚ] t.chevalleySystem ht negγ, -(2 * u ^ 2) • eneg⁆ = 0 := by
    rw [lie_smul, LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero,
      smul_zero]
  have hnil := (t.isNilpotent_ad_tmul_chevalleySystem ht K negγ u).exists_pow_apply_eq_zero
  have hexp := @TauCeti.expAd_apply_of_lie_lie_lie_eq_zero K L _ _ _
    instRat (u ⊗ₜ[ℚ] t.chevalleySystem ht negγ) eγ hnil (by rw [hbr1, hbr2, hbr3])
  rw [← t.rootExpGL_smul_eq_expAd ht K negγ u eγ, hbr1, hbr2] at hexp
  have heq : instRat.toModule = Module.compHom L (algebraMap ℚ K) := Subsingleton.elim _ _
  have hsmul : (@HSMul.hSMul ℚ L L (@instHSMul ℚ L instRat.toModule.toSMul)) 2⁻¹
      (-(2 * u ^ 2) • eneg) = (algebraMap ℚ K 2⁻¹) • (-(2 * u ^ 2) • eneg) := by
    rw [heq]; rfl
  rw [hsmul, smul_smul, map_inv₀, map_ofNat] at hexp
  have h2 : (2 : K)⁻¹ * -(2 * u ^ 2) = -(u ^ 2) := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    field_simp [h2ne]
  rw [h2, neg_smul] at hexp
  rw [hexp]
  abel

/-- Every element of `D.standardParabolic K ({i₀}ᶜ)` scales the highest root vector `e_θ` when
`θ = ω_{i₀}` in a simply-laced type. -/
private theorem contact_standardParabolic_scales_highestRoot
    {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i₀ : Fin t.rank) (θ : Fin t.numRoots)
    (hθ : (t.simplyConnectedRootDatum ht).root θ = Pi.single i₀ 1)
    {p : D.points K} (hp : p ∈ D.standardParabolic K ({i₀}ᶜ)) :
    ∃ c : Kˣ, D.adjointActionGL K p • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ) =
      (c : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ) := by
  let R := t.simplyConnectedRootDatum ht
  let eθ : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ
  have hcomm : ∀ x y : Fin t.numRoots, R.pairing x y = R.pairing y x :=
    t.pairing_simplyConnectedRootDatum_comm ht hs
  let lineStab : Subgroup (D.points K) :=
    { carrier := {g : D.points K | ∃ c : Kˣ, D.adjointActionGL K g • eθ = (c : K) • eθ}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
        refine ⟨ca * cb, ?_⟩
        rw [map_mul, mul_smul, hb, smul_comm, ha, smul_smul, mul_comm (cb : K) (ca : K),
          ← Units.val_mul]
      inv_mem' := by
        rintro a ⟨ca, ha⟩
        refine ⟨ca⁻¹, ?_⟩
        have h1 : D.adjointActionGL K a⁻¹ • (D.adjointActionGL K a • eθ) = eθ := by
          rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
        rw [ha, smul_comm] at h1
        have h2 := congrArg (fun z ↦ ((ca⁻¹ : Kˣ) : K) • z) h1
        simpa only [smul_smul, Units.inv_mul, one_smul] using h2 }
  have hpar_le : D.standardParabolic K ({i₀}ᶜ) ≤ lineStab := by
    rw [D.standardParabolic_le_iff K, D.borelSubgroup_le_iff K]
    have hfix : ∀ γ : Fin t.numRoots, 0 ≤ R.pairing θ γ →
        ∀ u : Multiplicative K, D.rootSubgroupPoints γ K u ∈ lineStab := by
      intro γ hpair u
      refine ⟨1, ?_⟩
      have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
      rw [hu, D.adjointActionGL_rootSubgroupPoints K γ _, Units.val_one, one_smul]
      let : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
        TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
      rw [t.rootExpGL_smul_eq_expAd ht K]
      refine TauCeti.expAd_apply_of_lie_eq_zero _ ?_
      rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      have hzero : ⁅t.chevalleySystem ht γ, t.chevalleySystem ht θ⁆ = 0 := by
        apply t.lie_chevalleySystem_eq_zero
        · rintro ⟨δ, hδ⟩
          have hp := RootPairing.pairing_eq_neg_one_of_root_eq_add hcomm (hδ.trans (add_comm _ _))
          omega
        · intro h0
          have hneg : R.root γ = -R.root θ := eq_neg_of_add_eq_zero_left h0
          have hp : R.pairing θ γ = -2 := by
            rw [hcomm θ γ, ← RootPairing.root_coroot_eq_pairing, hneg, map_neg,
              LinearMap.neg_apply, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
          omega
      rw [hzero, TensorProduct.tmul_zero]
    refine ⟨⟨fun γ hγ u ↦ hfix γ ?_ u, fun τ ↦ ?_⟩,
      fun j hj u ↦ hfix (t.negSimpleIndex ht j) ?_ u⟩
    · have hnn : 0 ≤ t.parabolicHeight ht ({i₀}ᶜ) ((t.rationalRootSystem ht).root γ) :=
        t.parabolicHeight_root_nonneg_of_isPos ht ({i₀}ᶜ) ((mem_posRoots _ _ _).mp hγ)
      rw [parabolicHeight_compl_singleton_of_isSimplyLaced hs i₀ γ] at hnn
      have hci : 0 ≤ R.coroot γ i₀ := by exact_mod_cast hnn
      rw [← RootPairing.root_coroot_eq_pairing, toLinearMap_simplyConnectedRootDatum, hθ,
        single_dotProduct, one_mul]
      exact hci
    · exact ⟨torusCharacter τ (D.coordinateRoot θ),
        adjointActionGL_torusPoints_chevalleySystem D K θ τ⟩
    · have hjne : j ≠ i₀ := fun heq ↦ hj (by simp [heq])
      have hneg_cor : R.coroot (t.negSimpleIndex ht j) = -Pi.single j 1 := by
        rw [t.negSimpleIndex_def ht j, RootPairing.coroot_reflectionPerm,
          RootPairing.coreflection_apply_self, t.coroot_simpleIndex ht j]
      rw [← RootPairing.root_coroot_eq_pairing, toLinearMap_simplyConnectedRootDatum, hθ,
        hneg_cor, dotProduct_neg, single_dotProduct, one_mul, Pi.single_eq_of_ne (Ne.symm hjne),
        neg_zero]
  exact hpar_le hp

private lemma map_trace_mapMatrix {n σ K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (f : MvPolynomial σ K →+* K) (M : Matrix n n (MvPolynomial σ K)) :
    f (Matrix.trace M) = Matrix.trace (f.mapMatrix M) :=
  AddMonoidHom.map_trace f M

private lemma eval_trace_comm_sq {n σ K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (f : MvPolynomial σ K →+* K) (E V0 V1 : Matrix n n (MvPolynomial σ K))
    {E' V0' V1' : Matrix n n K}
    (hE : f.mapMatrix E = E') (hV0 : f.mapMatrix V0 = V0') (hV1 : f.mapMatrix V1 = V1') :
    f ((Matrix.trace (E * (V0 * V1 - V1 * V0))) ^ 2) =
      (Matrix.trace (E' * (V0' * V1' - V1' * V0'))) ^ 2 := by
  rw [map_pow, map_trace_mapMatrix, map_mul, map_sub, map_mul, map_mul, hE, hV0, hV1]

private lemma eval_trace_triple {n σ K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (f : MvPolynomial σ K →+* K) (E V0 V1 : Matrix n n (MvPolynomial σ K))
    {E' V0' V1' : Matrix n n K}
    (hE : f.mapMatrix E = E') (hV0 : f.mapMatrix V0 = V0') (hV1 : f.mapMatrix V1 = V1') :
    f (Matrix.trace (E * V0) * Matrix.trace (E * V1) * Matrix.trace (V0 * V1)) =
      Matrix.trace (E' * V0') * Matrix.trace (E' * V1') * Matrix.trace (V0' * V1') := by
  rw [map_mul, map_mul, map_trace_mapMatrix, map_trace_mapMatrix, map_trace_mapMatrix,
    map_mul, map_mul, map_mul, hE, hV0, hV1]

private lemma trace_comm_sq_smul {n K : Type*} [Fintype n] [Field K]
    (d0 d1 : K) (E M0 M1 : Matrix n n K) :
    (Matrix.trace (E * ((d0 • M0) * (d1 • M1) - (d1 • M1) * (d0 • M0)))) ^ 2 =
      ((d0 * d1) ^ 2) * (Matrix.trace (E * (M0 * M1 - M1 * M0))) ^ 2 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm d1 d0, ← smul_sub, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  ring

private lemma trace_triple_smul {n K : Type*} [Fintype n] [Field K]
    (d0 d1 : K) (E M0 M1 : Matrix n n K) :
    Matrix.trace (E * (d0 • M0)) * Matrix.trace (E * (d1 • M1)) *
      Matrix.trace ((d0 • M0) * (d1 • M1)) =
      ((d0 * d1) ^ 2) *
        (Matrix.trace (E * M0) * Matrix.trace (E * M1) * Matrix.trace (M0 * M1)) := by
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma gl_smul_smul {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K]
    (φ : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht))
    (c : K) (v : K ⊗[ℚ] t.lieAlgebra ht) :
    φ • (c • v) = c • (φ • v) :=
  map_smul φ.val c v

private lemma gl_mul_smul {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K]
    (φ ψ : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht))
    (v : K ⊗[ℚ] t.lieAlgebra ht) :
    (φ * ψ) • v = φ • (ψ • v) :=
  mul_smul φ ψ v

private lemma gl_smul_add {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K]
    (φ : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht))
    (u v : K ⊗[ℚ] t.lieAlgebra ht) :
    φ • (u + v) = φ • u + φ • v :=
  map_add φ.val u v

private lemma gl_one_smul {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (v : K ⊗[ℚ] t.lieAlgebra ht) :
    (1 : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)) • v = v :=
  one_smul _ v

private lemma lie_smul_left {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (c : K) (u v : K ⊗[ℚ] t.lieAlgebra ht) :
    ⁅c • u, v⁆ = c • ⁅u, v⁆ :=
  smul_lie c u v

private lemma lie_smul_right {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [CharZero K] (c : K) (u v : K ⊗[ℚ] t.lieAlgebra ht) :
    ⁅u, c • v⁆ = c • ⁅u, v⁆ :=
  lie_smul c u v

private lemma adjointActionGL_mul_mul_scale {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (b g p : D.points K) (e : K ⊗[ℚ] t.lieAlgebra ht) (c : K)
    (hp : D.adjointActionGL K p • e = c • e) :
    D.adjointActionGL K (b * g * p) • e =
      c • (D.adjointActionGL K b • (D.adjointActionGL K g • e)) := by
  rw [map_mul, map_mul, gl_mul_smul K, gl_mul_smul K, hp, gl_smul_smul K, gl_smul_smul K]

private noncomputable def contactVmat {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K]
    (θ : Fin t.numRoots) (k : Fin 2) :
    Matrix (Fin D.dim) (Fin D.dim) (MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
  let Xmat : Matrix (Fin D.dim) (Fin D.dim) (MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
    Matrix.of fun r s ↦ MvPolynomial.X (k, r, s)
  let EθP := (D.matrixRep K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)).map MvPolynomial.C
  Xmat * EθP * Xmat.adjugate

private noncomputable def contactPolyP {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K] (θ : Fin t.numRoots) :
    MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
  let EθP := (D.matrixRep K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)).map MvPolynomial.C
  let V0 := contactVmat D K θ 0
  let V1 := contactVmat D K θ 1
  (Matrix.trace (EθP * (V0 * V1 - V1 * V0))) ^ 2

private noncomputable def contactPolyQ {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K] (θ : Fin t.numRoots) :
    MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
  let EθP := (D.matrixRep K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)).map MvPolynomial.C
  let V0 := contactVmat D K θ 0
  let V1 := contactVmat D K θ 1
  Matrix.trace (EθP * V0) * Matrix.trace (EθP * V1) * Matrix.trace (V0 * V1)

private theorem mapMatrix_contactVmat {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (θ : Fin t.numRoots) (g : Fin 2 → D.points K) (k : Fin 2) :
    (MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)).mapMatrix
        (contactVmat D K θ k) =
      (((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K).det) •
        D.matrixRep K (D.adjointActionGL K (g k) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)) := by
  let ev : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K →+* K :=
    MvPolynomial.eval fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
      ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2
  have hX : ev.mapMatrix (Matrix.of fun r s : Fin D.dim ↦ MvPolynomial.X (k, r, s)) =
      (g k : GL (Fin D.dim) K).val := by
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ev, MvPolynomial.eval_X]
  have hE : ev.mapMatrix
      ((D.matrixRep K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)).map MvPolynomial.C) =
      D.matrixRep K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ) := by
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ev, MvPolynomial.eval_C]
  have hadj : ((g k : GL (Fin D.dim) K).val).adjugate =
      ((g k : GL (Fin D.dim) K).val).det • (((g k)⁻¹ : D.points K) : GL (Fin D.dim) K).val := by
    set G := (g k : GL (Fin D.dim) K).val
    set Gi := (((g k)⁻¹ : D.points K) : GL (Fin D.dim) K).val
    have hGiG : Gi * G = 1 := by
      have h1 : (((g k)⁻¹ * g k : D.points K) : GL (Fin D.dim) K).val = 1 := by simp
      simpa only [Subgroup.coe_mul, Units.val_mul] using h1
    calc G.adjugate = (Gi * G) * G.adjugate := by rw [hGiG, Matrix.one_mul]
      _ = Gi * (G * G.adjugate) := by rw [Matrix.mul_assoc]
      _ = Gi * (G.det • (1 : Matrix (Fin D.dim) (Fin D.dim) K)) := by rw [Matrix.mul_adjugate]
      _ = G.det • Gi := by rw [mul_smul_comm, Matrix.mul_one]
  dsimp only [contactVmat]
  rw [map_mul, map_mul, RingHom.map_adjugate, hX, hE, hadj, mul_smul_comm,
    D.matrixRep_adjointActionGL K (g k)]

private theorem eval_contactPolyP {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (θ : Fin t.numRoots) (g : Fin 2 → D.points K) :
    MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
        (contactPolyP D K θ) =
      (((g 0 : GL (Fin D.dim) K).val.det * (g 1 : GL (Fin D.dim) K).val.det) ^ 2) *
        (traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)
          ⁅D.adjointActionGL K (g 0) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ),
           D.adjointActionGL K (g 1) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)⁆) ^ 2 := by
  let ev : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K →+* K :=
    MvPolynomial.eval fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
      ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2
  let eθ : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ
  let d0 := (g 0 : GL (Fin D.dim) K).val.det
  let d1 := (g 1 : GL (Fin D.dim) K).val.det
  let v0 := D.adjointActionGL K (g 0) • eθ
  let v1 := D.adjointActionGL K (g 1) • eθ
  have hE : ev.mapMatrix ((D.matrixRep K eθ).map MvPolynomial.C) = D.matrixRep K eθ := by
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ev, MvPolynomial.eval_C]
  have hstep := eval_trace_comm_sq ev ((D.matrixRep K eθ).map MvPolynomial.C)
    (contactVmat D K θ 0) (contactVmat D K θ 1) hE
    (mapMatrix_contactVmat D K θ g 0) (mapMatrix_contactVmat D K θ g 1)
  have hsmul := trace_comm_sq_smul d0 d1 (D.matrixRep K eθ) (D.matrixRep K v0) (D.matrixRep K v1)
  have hlie : D.matrixRep K v0 * D.matrixRep K v1 - D.matrixRep K v1 * D.matrixRep K v0 =
      D.matrixRep K ⁅v0, v1⁆ := by
    rw [LieHom.map_lie, Ring.lie_def]
  have hfinal := hstep.trans hsmul
  rw [hlie] at hfinal
  exact hfinal

private theorem eval_contactPolyQ {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (θ : Fin t.numRoots) (g : Fin 2 → D.points K) :
    MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
        (contactPolyQ D K θ) =
      (((g 0 : GL (Fin D.dim) K).val.det * (g 1 : GL (Fin D.dim) K).val.det) ^ 2) *
        (traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)
            (D.adjointActionGL K (g 0) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)) *
          traceForm D K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)
            (D.adjointActionGL K (g 1) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ)) *
          traceForm D K
            (D.adjointActionGL K (g 0) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ))
            (D.adjointActionGL K (g 1) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ))) := by
  let ev : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K →+* K :=
    MvPolynomial.eval fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
      ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2
  let eθ : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ
  let d0 := (g 0 : GL (Fin D.dim) K).val.det
  let d1 := (g 1 : GL (Fin D.dim) K).val.det
  let v0 := D.adjointActionGL K (g 0) • eθ
  let v1 := D.adjointActionGL K (g 1) • eθ
  have hE : ev.mapMatrix ((D.matrixRep K eθ).map MvPolynomial.C) = D.matrixRep K eθ := by
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ev, MvPolynomial.eval_C]
  have hstep := eval_trace_triple ev ((D.matrixRep K eθ).map MvPolynomial.C)
    (contactVmat D K θ 0) (contactVmat D K θ 1) hE
    (mapMatrix_contactVmat D K θ g 0) (mapMatrix_contactVmat D K θ g 1)
  exact hstep.trans
    (trace_triple_smul d0 d1 (D.matrixRep K eθ) (D.matrixRep K v0) (D.matrixRep K v1))

private lemma contact_ratio_cancel {K : Type*} [CommRing K]
    (d d' c0 c1 cb P Q0 Q1 Q01 : K) :
    (d' * (c0 * c1 * cb * P) ^ 2) * (d * (Q0 * Q1 * Q01)) =
      (d * P ^ 2) * (d' * ((c0 * cb * Q0) * (c1 * cb * Q1) * (c0 * c1 * Q01))) := by
  ring

private lemma contact_trace_scales {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (e v₀ v₁ v₀' v₁' : K ⊗[ℚ] t.lieAlgebra ht) (b : D.points K) (c₀ c₁ cb : K)
    (hv₀' : v₀' = c₀ • (D.adjointActionGL K b • v₀))
    (hv₁' : v₁' = c₁ • (D.adjointActionGL K b • v₁))
    (hcb : D.adjointActionGL K b⁻¹ • e = cb • e) :
    traceForm D K e ⁅v₀', v₁'⁆ = c₀ * c₁ * cb * traceForm D K e ⁅v₀, v₁⁆ ∧
      traceForm D K e v₀' = c₀ * cb * traceForm D K e v₀ ∧
      traceForm D K e v₁' = c₁ * cb * traceForm D K e v₁ ∧
      traceForm D K v₀' v₁' = c₀ * c₁ * traceForm D K v₀ v₁ := by
  have hB_b : ∀ z : K ⊗[ℚ] t.lieAlgebra ht,
      traceForm D K e (D.adjointActionGL K b • z) = cb * traceForm D K e z := by
    intro z
    calc traceForm D K e (D.adjointActionGL K b • z)
        = traceForm D K (D.adjointActionGL K b⁻¹ • e)
            (D.adjointActionGL K b⁻¹ • (D.adjointActionGL K b • z)) :=
          (traceForm_adjointActionGL D K b⁻¹ _ _).symm
      _ = traceForm D K (cb • e) z := by
          rw [hcb, ← gl_mul_smul K, ← map_mul, inv_mul_cancel, map_one, gl_one_smul K]
      _ = cb * traceForm D K e z := traceForm_smul_left D K _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv₀', hv₁', lie_smul_left K, lie_smul_right K, traceForm_smul_right, traceForm_smul_right,
      ← t.map_lie_of_mem_innerAutGroup ht K (D.adjointActionGL_mem_innerAutGroup K b), hB_b]
    ring
  · rw [hv₀', traceForm_smul_right, hB_b]; ring
  · rw [hv₁', traceForm_smul_right, hB_b]; ring
  · rw [hv₀', hv₁', traceForm_smul_left, traceForm_smul_right, traceForm_adjointActionGL D K b]
    ring

private theorem contactPoly_invariant {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i₀ : Fin t.rank) (θ : Fin t.numRoots)
    (hθ : (t.simplyConnectedRootDatum ht).root θ = Pi.single i₀ 1)
    (g : Fin 2 → D.points K) (b : D.borelSubgroup K)
    (p₀ p₁ : D.standardParabolic K ({i₀}ᶜ)) :
    let g' : Fin 2 → D.points K := ![(b : D.points K) * g 0 * p₀, (b : D.points K) * g 1 * p₁]
    let evalM (x : Fin 2 → D.points K) (f : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) : K :=
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) f
    evalM g (contactPolyQ D K θ) ≠ 0 → evalM g' (contactPolyQ D K θ) ≠ 0 →
      evalM g' (contactPolyP D K θ) * evalM g (contactPolyQ D K θ) =
        evalM g (contactPolyP D K θ) * evalM g' (contactPolyQ D K θ) := by
  intro g' evalM _ _
  let eθ : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht θ
  obtain ⟨c₀, hc₀⟩ := contact_standardParabolic_scales_highestRoot hs D K i₀ θ hθ p₀.2
  obtain ⟨c₁, hc₁⟩ := contact_standardParabolic_scales_highestRoot hs D K i₀ θ hθ p₁.2
  have hbinv_mem : ((b : D.points K)⁻¹) ∈ D.standardParabolic K ({i₀}ᶜ) :=
    (D.standardParabolic K ({i₀}ᶜ)).inv_mem
      (D.borelSubgroup_le_standardParabolic K ({i₀}ᶜ) b.2)
  obtain ⟨cb, hcb⟩ := contact_standardParabolic_scales_highestRoot hs D K i₀ θ hθ hbinv_mem
  have hv₀' := adjointActionGL_mul_mul_scale D K (b : D.points K) (g 0) p₀ eθ c₀ hc₀
  have hv₁' := adjointActionGL_mul_mul_scale D K (b : D.points K) (g 1) p₁ eθ c₁ hc₁
  obtain ⟨hP', hQ0', hQ1', hQ01'⟩ :=
    contact_trace_scales D K eθ (D.adjointActionGL K (g 0) • eθ) (D.adjointActionGL K (g 1) • eθ)
      (D.adjointActionGL K (g' 0) • eθ) (D.adjointActionGL K (g' 1) • eθ)
      (b : D.points K) c₀ c₁ cb hv₀' hv₁' hcb
  have hPg' := (eval_contactPolyP D K θ g').trans (congrArg (fun z ↦ _ * z ^ 2) hP')
  have hQg' := (eval_contactPolyQ D K θ g').trans
    (congrArg (_ * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) hQ0' hQ1') hQ01'))
  exact (congrArg₂ (· * ·) hPg' (eval_contactPolyQ D K θ g)).trans
    ((contact_ratio_cancel _ _ _ _ _ _ _ _ _).trans
      (congrArg₂ (· * ·) (eval_contactPolyP D K θ g) hQg').symm)

private lemma det_points_ne_zero {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K] (g : D.points K) :
    ((g : GL (Fin D.dim) K).val).det ≠ 0 := by
  intro h0
  have h1 : (((g * g⁻¹ : D.points K) : GL (Fin D.dim) K).val).det = 1 := by simp
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private theorem contact_eval_x_Q_ne_zero {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (θ : Fin t.numRoots) :
    let negθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
    let x : Fin 2 → D.points K :=
      ![D.rootSubgroupPoints negθ K (Multiplicative.ofAdd (1 : K)),
        D.rootSubgroupPoints negθ K (Multiplicative.ofAdd (2 : K))]
    MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
        (contactPolyQ D K θ) ≠ 0 := by
  intro negθ x
  let e (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ
  let h (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ
  let c : K := traceForm D K (e θ) (e negθ)
  have hc_ne : c ≠ 0 := traceForm_chevalleySystem_neg_ne_zero D K θ
  have hB_hh : traceForm D K (h θ) (h θ) = 2 * c := by
    have h1 := traceForm_corootElem_corootElem_eq D K θ θ
    rw [RootPairing.pairing_same, Int.cast_ofNat] at h1
    exact h1
  have hB_eh : ∀ γ δ : Fin t.numRoots, traceForm D K (e γ) (h δ) = 0 :=
    fun γ δ ↦ traceForm_chevalleySystem_corootElem_eq_zero D K γ δ
  have hB_he : ∀ γ δ : Fin t.numRoots, traceForm D K (h γ) (e δ) = 0 :=
    fun γ δ ↦ (traceForm_comm D K _ _).trans (hB_eh δ γ)
  have hB_ee_self : ∀ γ : Fin t.numRoots, traceForm D K (e γ) (e γ) = 0 := fun γ ↦
    traceForm_chevalleySystem_eq_zero_of_add_ne_zero D K (fun h0 ↦ by
      have hr0 : (t.simplyConnectedRootDatum ht).root γ = 0 :=
        funext fun k ↦ by have hk := congrFun h0 k; simp at hk; omega
      have hp : (t.simplyConnectedRootDatum ht).pairing γ γ = 0 := by
        rw [← RootPairing.root_coroot_eq_pairing, hr0, map_zero, LinearMap.zero_apply]
      rw [RootPairing.pairing_same] at hp
      norm_num at hp)
  have hvx0 : D.adjointActionGL K (x 0) • e θ = e θ - h θ - e negθ := by
    change D.adjointActionGL K (D.rootSubgroupPoints negθ K (Multiplicative.ofAdd (1 : K))) •
      e θ = _
    rw [D.adjointActionGL_rootSubgroupPoints K]
    have h1 := rootExpGL_neg_apply_self (ht := ht) K θ (1 : K)
    rw [one_smul, one_pow, one_smul] at h1
    exact h1
  have hvx1 : D.adjointActionGL K (x 1) • e θ = e θ - (2 : K) • h θ - (4 : K) • e negθ := by
    change D.adjointActionGL K (D.rootSubgroupPoints negθ K (Multiplicative.ofAdd (2 : K))) •
      e θ = _
    rw [D.adjointActionGL_rootSubgroupPoints K]
    have h2 := rootExpGL_neg_apply_self (ht := ht) K θ (2 : K)
    have hsq : (2 : K) ^ 2 = 4 := by norm_num
    rw [hsq] at h2
    exact h2
  have hB_eθ_vx0 : traceForm D K (e θ) (D.adjointActionGL K (x 0) • e θ) = -c := by
    rw [hvx0, traceForm_sub_right, traceForm_sub_right, hB_ee_self θ, hB_eh θ θ]
    dsimp only [c]; ring
  have hB_eθ_vx1 : traceForm D K (e θ) (D.adjointActionGL K (x 1) • e θ) = -4 * c := by
    rw [hvx1, traceForm_sub_right, traceForm_sub_right, traceForm_smul_right,
      traceForm_smul_right, hB_ee_self θ, hB_eh θ θ]
    dsimp only [c]; ring
  have hB_vx0_vx1 : traceForm D K (D.adjointActionGL K (x 0) • e θ)
      (D.adjointActionGL K (x 1) • e θ) = -c := by
    rw [hvx0, hvx1]
    simp only [traceForm_sub_left, traceForm_sub_right, traceForm_smul_right, hB_ee_self, hB_eh,
      hB_he, hB_hh]
    have hsym : traceForm D K (e negθ) (e θ) = c := traceForm_comm D K _ _
    rw [hsym]
    dsimp only [c]; ring
  rw [eval_contactPolyQ D K θ x]
  change (((x 0 : GL (Fin D.dim) K).val.det * (x 1 : GL (Fin D.dim) K).val.det) ^ 2) *
    (traceForm D K (e θ) (D.adjointActionGL K (x 0) • e θ) *
      traceForm D K (e θ) (D.adjointActionGL K (x 1) • e θ) *
      traceForm D K (D.adjointActionGL K (x 0) • e θ) (D.adjointActionGL K (x 1) • e θ)) ≠ 0
  rw [hB_eθ_vx0, hB_eθ_vx1, hB_vx0_vx1]
  have hdet2 : ((x 0 : GL (Fin D.dim) K).val.det * (x 1 : GL (Fin D.dim) K).val.det) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (det_points_ne_zero D K (x 0)) (det_points_ne_zero D K (x 1)))
  have h4 : (-c) * (-4 * c) * (-c) = -(4 * c ^ 3) := by ring
  rw [h4]
  exact mul_ne_zero hdet2 (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc_ne)))

private theorem contact_structConst_neg {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K]
    (α β θ : Fin t.numRoots)
    (hadd : (t.simplyConnectedRootDatum ht).root θ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    let R := t.simplyConnectedRootDatum ht
    t.structureConstant ht (R.reflectionPerm α α) θ = t.structureConstant ht α β ∧
      t.structureConstant ht (R.reflectionPerm β β) θ = -t.structureConstant ht α β := by
  intro R
  let neg (γ : Fin t.numRoots) : Fin t.numRoots := R.reflectionPerm γ γ
  let e (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ
  let h (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ
  have hcomm : ∀ x y : Fin t.numRoots, R.pairing x y = R.pairing y x :=
    t.pairing_simplyConnectedRootDatum_comm ht hs
  have hpair_αθ : R.pairing α θ = 1 := RootPairing.pairing_eq_one_of_root_eq_add hcomm hadd
  have hpair_θα : R.pairing θ α = 1 := (hcomm θ α).trans hpair_αθ
  have hpair_βθ : R.pairing β θ = 1 :=
    RootPairing.pairing_eq_one_of_root_eq_add hcomm (hadd.trans (add_comm _ _))
  have hpair_θβ : R.pairing θ β = 1 := (hcomm θ β).trans hpair_βθ
  let c : K := traceForm D K (e θ) (e (neg θ))
  have hc_ne : c ≠ 0 := traceForm_chevalleySystem_neg_ne_zero D K θ
  have hB_eα_negα : traceForm D K (e α) (e (neg α)) = c := by
    have h1 := traceForm_corootElem_corootElem_eq D K α θ
    have h2 := traceForm_corootElem_corootElem_eq D K θ α
    rw [hpair_αθ, Int.cast_one, one_mul] at h1
    rw [hpair_θα, Int.cast_one, one_mul] at h2
    calc traceForm D K (e α) (e (neg α)) = traceForm D K (h α) (h θ) := h1.symm
      _ = traceForm D K (h θ) (h α) := traceForm_comm D K _ _
      _ = c := h2
  have hB_eβ_negβ : traceForm D K (e β) (e (neg β)) = c := by
    have h1 := traceForm_corootElem_corootElem_eq D K β θ
    have h2 := traceForm_corootElem_corootElem_eq D K θ β
    rw [hpair_βθ, Int.cast_one, one_mul] at h1
    rw [hpair_θβ, Int.cast_one, one_mul] at h2
    calc traceForm D K (e β) (e (neg β)) = traceForm D K (h β) (h θ) := h1.symm
      _ = traceForm D K (h θ) (h β) := traceForm_comm D K _ _
      _ = c := h2
  let s : ℤ := t.structureConstant ht α β
  have hneg_root : ∀ γ : Fin t.numRoots, R.root (neg γ) = -R.root γ := fun γ ↦ by simp [neg]
  have hadd_β_negθ : R.root (neg α) = R.root β + R.root (neg θ) := by
    rw [hneg_root, hneg_root, hadd]; abel
  have hadd_α_negθ : R.root (neg β) = R.root α + R.root (neg θ) := by
    rw [hneg_root, hneg_root, hadd]; abel
  have hN_β_negθ : t.structureConstant ht β (neg θ) = s := by
    have hbr_αβ : ⁅e α, e β⁆ = (s : K) • e θ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_eq_structureConstant_zsmul hadd, tmul_int_smul]
    have hbr_βnθ : ⁅e β, e (neg θ)⁆ = (t.structureConstant ht β (neg θ) : K) • e (neg α) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_eq_structureConstant_zsmul hadd_β_negθ, tmul_int_smul]
    have heq : (s : K) * c = (t.structureConstant ht β (neg θ) : K) * c := by
      calc (s : K) * c = traceForm D K ⁅e α, e β⁆ (e (neg θ)) := by
            rw [hbr_αβ, traceForm_smul_left]
        _ = traceForm D K (e α) ⁅e β, e (neg θ)⁆ := traceForm_lie_left D K _ _ _
        _ = (t.structureConstant ht β (neg θ) : K) * c := by
            rw [hbr_βnθ, traceForm_smul_right, hB_eα_negα]
    exact Int.cast_injective (mul_right_cancel₀ hc_ne heq.symm)
  have hN_α_negθ : t.structureConstant ht α (neg θ) = -s := by
    have hbr_βα : ⁅e β, e α⁆ = (-(s : K)) • e θ := by
      rw [← lie_skew, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_eq_structureConstant_zsmul hadd, tmul_int_smul, neg_smul]
    have hbr_αnθ : ⁅e α, e (neg θ)⁆ = (t.structureConstant ht α (neg θ) : K) • e (neg β) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_eq_structureConstant_zsmul hadd_α_negθ, tmul_int_smul]
    have heq : (-(s : K)) * c = (t.structureConstant ht α (neg θ) : K) * c := by
      calc (-(s : K)) * c = traceForm D K ⁅e β, e α⁆ (e (neg θ)) := by
            rw [hbr_βα, traceForm_smul_left]
        _ = traceForm D K (e β) ⁅e α, e (neg θ)⁆ := traceForm_lie_left D K _ _ _
        _ = (t.structureConstant ht α (neg θ) : K) * c := by
            rw [hbr_αnθ, traceForm_smul_right, hB_eβ_negβ]
    have hcast : ((t.structureConstant ht α (neg θ) : ℤ) : K) = ((-s : ℤ) : K) := by
      rw [Int.cast_neg]
      exact mul_right_cancel₀ hc_ne heq.symm
    exact Int.cast_injective hcast
  refine ⟨?_, ?_⟩
  · have hch := t.structureConstant_reflectionPerm_self_reflectionPerm_self (ht := ht) α (neg θ)
    have hnn : R.reflectionPerm (neg θ) (neg θ) = θ := reflectionPerm_self_invol θ
    change t.structureConstant ht (neg α) (R.reflectionPerm (neg θ) (neg θ)) =
      -t.structureConstant ht α (neg θ) at hch
    rw [hnn, hN_α_negθ, neg_neg] at hch
    exact hch
  · have hch := t.structureConstant_reflectionPerm_self_reflectionPerm_self (ht := ht) β (neg θ)
    have hnn : R.reflectionPerm (neg θ) (neg θ) = θ := reflectionPerm_self_invol θ
    change t.structureConstant ht (neg β) (R.reflectionPerm (neg θ) (neg θ)) =
      -t.structureConstant ht β (neg θ) at hch
    rw [hnn, hN_β_negθ] at hch
    exact hch

private theorem contact_y1_action {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (α β θ : Fin t.numRoots)
    (hadd : (t.simplyConnectedRootDatum ht).root θ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    let R := t.simplyConnectedRootDatum ht
    let neg (γ : Fin t.numRoots) : Fin t.numRoots := R.reflectionPerm γ γ
    let e (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ
    let h (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ
    let s : ℤ := t.structureConstant ht α β
    D.adjointActionGL K
      (D.rootSubgroupPoints (neg β) K (Multiplicative.ofAdd (1 : K)) *
        D.rootSubgroupPoints (neg α) K (Multiplicative.ofAdd (1 : K))) • e θ =
      e θ - (s : K) • e α + (s : K) • (e β - h β - e (neg β)) := by
  intro R neg e h s
  have hcomm : ∀ x y : Fin t.numRoots, R.pairing x y = R.pairing y x :=
    t.pairing_simplyConnectedRootDatum_comm ht hs
  have hpair_αβ : R.pairing α β = -1 := RootPairing.pairing_eq_neg_one_of_root_eq_add hcomm hadd
  have hpair_βα : R.pairing β α = -1 := (hcomm β α).trans hpair_αβ
  have hneg_root : ∀ γ : Fin t.numRoots, R.root (neg γ) = -R.root γ := fun γ ↦ by simp [neg]
  have hadd_negβ_θ : R.root α = R.root (neg β) + R.root θ := by rw [hneg_root, hadd]; abel
  have hadd_negα_θ : R.root β = R.root (neg α) + R.root θ := by rw [hneg_root, hadd]; abel
  obtain ⟨hN_negα_θ, hN_negβ_θ⟩ := contact_structConst_neg hs D K α β θ hadd
  have hlie_negα_β : ⁅t.chevalleySystem ht (neg α), t.chevalleySystem ht β⁆ = 0 := by
    apply t.lie_chevalleySystem_eq_zero
    · rintro ⟨δ, hδ⟩
      have hp := RootPairing.pairing_eq_neg_one_of_root_eq_add hcomm hδ
      have hp' : R.pairing (neg α) β = -R.pairing α β := by simp [neg]
      rw [hp', hpair_αβ] at hp; norm_num at hp
    · intro h0
      have heq : R.root β = R.root α := by
        rw [hneg_root] at h0; exact (neg_add_eq_zero.mp h0).symm
      have hp : R.pairing β α = 2 := by
        rw [← RootPairing.root_coroot_eq_pairing, heq, RootPairing.root_coroot_eq_pairing,
          RootPairing.pairing_same]
      omega
  have hlie_negβ_α : ⁅t.chevalleySystem ht (neg β), t.chevalleySystem ht α⁆ = 0 := by
    apply t.lie_chevalleySystem_eq_zero
    · rintro ⟨δ, hδ⟩
      have hp := RootPairing.pairing_eq_neg_one_of_root_eq_add hcomm hδ
      have hp' : R.pairing (neg β) α = -R.pairing β α := by simp [neg]
      rw [hp', hpair_βα] at hp; norm_num at hp
    · intro h0
      have heq : R.root α = R.root β := by
        rw [hneg_root] at h0; exact (neg_add_eq_zero.mp h0).symm
      have hp : R.pairing α β = 2 := by
        rw [← RootPairing.root_coroot_eq_pairing, heq, RootPairing.root_coroot_eq_pairing,
          RootPairing.pairing_same]
      omega
  have hexp_negα_θ : t.rootExpGL ht K (neg α) 1 • e θ = e θ + (s : K) • e β := by
    let : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
      TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
    rw [t.rootExpGL_smul_eq_expAd ht K]
    have h1 : ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (neg α), e θ⁆ = (s : K) • e β := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_eq_structureConstant_zsmul hadd_negα_θ, hN_negα_θ, tmul_int_smul]
    have h2 : ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (neg α), (s : K) • e β⁆ = 0 := by
      rw [lie_smul_right K, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hlie_negα_β,
        TensorProduct.tmul_zero, smul_zero]
    rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ (by rw [h1, h2]), h1]
  have hexp_negβ_θ : t.rootExpGL ht K (neg β) 1 • e θ = e θ - (s : K) • e α := by
    let : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
      TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
    rw [t.rootExpGL_smul_eq_expAd ht K]
    have h1 : ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (neg β), e θ⁆ = -((s : K) • e α) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_eq_structureConstant_zsmul hadd_negβ_θ, hN_negβ_θ, tmul_int_smul,
        Int.cast_neg, neg_smul]
    have h2 : ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (neg β), -((s : K) • e α)⁆ = 0 := by
      rw [lie_neg, lie_smul_right K, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hlie_negβ_α,
        TensorProduct.tmul_zero, smul_zero, neg_zero]
    rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ (by rw [h1, h2]), h1]
    abel
  have hβ : t.rootExpGL ht K (neg β) 1 • e β = e β - h β - e (neg β) := by
    have h1 := rootExpGL_neg_apply_self (ht := ht) K β (1 : K)
    rw [one_smul, one_pow, one_smul] at h1
    exact h1
  rw [map_mul, gl_mul_smul K, D.adjointActionGL_rootSubgroupPoints K,
    D.adjointActionGL_rootSubgroupPoints K, hexp_negα_θ, gl_smul_add K, gl_smul_smul K,
    hexp_negβ_θ, hβ]

private theorem contact_eval_y_P_Q {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i₀ : Fin t.rank) (θ β : Fin t.numRoots)
    (hadd : (t.simplyConnectedRootDatum ht).root θ =
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i₀) +
        (t.simplyConnectedRootDatum ht).root β) :
    let R := t.simplyConnectedRootDatum ht
    let α := t.simpleIndex ht i₀
    let y : Fin 2 → D.points K :=
      ![D.rootSubgroupPoints (R.reflectionPerm θ θ) K (Multiplicative.ofAdd (1 : K)),
        D.rootSubgroupPoints (R.reflectionPerm β β) K (Multiplicative.ofAdd (1 : K)) *
          D.rootSubgroupPoints (R.reflectionPerm α α) K (Multiplicative.ofAdd (1 : K))]
    MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((y q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
        (contactPolyQ D K θ) = 0 ∧
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((y q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
        (contactPolyP D K θ) ≠ 0 := by
  intro R α y
  let neg (γ : Fin t.numRoots) : Fin t.numRoots := R.reflectionPerm γ γ
  let e (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ
  let h (γ : Fin t.numRoots) : K ⊗[ℚ] t.lieAlgebra ht := (1 : K) ⊗ₜ[ℚ] corootElem (ht := ht) γ
  let s : ℤ := t.structureConstant ht α β
  have hs_ne : s ≠ 0 := t.structureConstant_ne_zero ⟨θ, hadd⟩
  have hcomm : ∀ x y : Fin t.numRoots, R.pairing x y = R.pairing y x :=
    t.pairing_simplyConnectedRootDatum_comm ht hs
  have hpair_θα : R.pairing θ α = 1 :=
    (hcomm θ α).trans (RootPairing.pairing_eq_one_of_root_eq_add hcomm hadd)
  have hpair_θβ : R.pairing θ β = 1 :=
    (hcomm θ β).trans (RootPairing.pairing_eq_one_of_root_eq_add hcomm (hadd.trans (add_comm _ _)))
  let c : K := traceForm D K (e θ) (e (neg θ))
  have hc_ne : c ≠ 0 := traceForm_chevalleySystem_neg_ne_zero D K θ
  have hB_hθhβ : traceForm D K (h θ) (h β) = c := by
    have h1 := traceForm_corootElem_corootElem_eq D K θ β
    rw [hpair_θβ, Int.cast_one, one_mul] at h1
    exact h1
  have hroot_ne_zero : ∀ γ : Fin t.numRoots, R.root γ ≠ 0 := fun γ h0 ↦ by
    have hp : R.pairing γ γ = 0 := by
      rw [← RootPairing.root_coroot_eq_pairing, h0, map_zero, LinearMap.zero_apply]
    rw [RootPairing.pairing_same] at hp
    norm_num at hp
  have hB_eh : ∀ γ δ : Fin t.numRoots, traceForm D K (e γ) (h δ) = 0 :=
    fun γ δ ↦ traceForm_chevalleySystem_corootElem_eq_zero D K γ δ
  have hB_he : ∀ γ δ : Fin t.numRoots, traceForm D K (h γ) (e δ) = 0 :=
    fun γ δ ↦ (traceForm_comm D K _ _).trans (hB_eh δ γ)
  have hB_ee_self : ∀ γ : Fin t.numRoots, traceForm D K (e γ) (e γ) = 0 := fun γ ↦
    traceForm_chevalleySystem_eq_zero_of_add_ne_zero D K (fun h0 ↦
      hroot_ne_zero γ (funext fun k ↦ by have hk := congrFun h0 k; simp at hk; omega))
  have hvy0 : D.adjointActionGL K (y 0) • e θ = e θ - h θ - e (neg θ) := by
    change D.adjointActionGL K (D.rootSubgroupPoints (neg θ) K (Multiplicative.ofAdd (1 : K))) •
      e θ = _
    rw [D.adjointActionGL_rootSubgroupPoints K]
    have h1 := rootExpGL_neg_apply_self (ht := ht) K θ (1 : K)
    rw [one_smul, one_pow, one_smul] at h1
    exact h1
  have hvy1 : D.adjointActionGL K (y 1) • e θ =
      e θ - (s : K) • e α + (s : K) • (e β - h β - e (neg β)) :=
    contact_y1_action hs D K α β θ hadd
  have hB_eθ_vy1 : traceForm D K (e θ) (D.adjointActionGL K (y 1) • e θ) = 0 := by
    have hne_θα : R.root θ + R.root α ≠ 0 := fun h0 ↦ by
      have hp : R.pairing θ α = -2 := by
        rw [← RootPairing.root_coroot_eq_pairing, eq_neg_of_add_eq_zero_left h0, map_neg,
          LinearMap.neg_apply, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
      omega
    have hne_θβ : R.root θ + R.root β ≠ 0 := fun h0 ↦ by
      have hp : R.pairing θ β = -2 := by
        rw [← RootPairing.root_coroot_eq_pairing, eq_neg_of_add_eq_zero_left h0, map_neg,
          LinearMap.neg_apply, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
      omega
    have hne_θnβ : R.root θ + R.root (neg β) ≠ 0 := by
      have hnegβ : R.root (neg β) = -R.root β := by simp [neg]
      rw [hnegβ, hadd]
      have hsimp : R.root α + R.root β + -R.root β = R.root α := by abel
      rw [hsimp]
      exact hroot_ne_zero α
    have hB_θα : traceForm D K (e θ) (e α) = 0 :=
      traceForm_chevalleySystem_eq_zero_of_add_ne_zero D K hne_θα
    have hB_θβ : traceForm D K (e θ) (e β) = 0 :=
      traceForm_chevalleySystem_eq_zero_of_add_ne_zero D K hne_θβ
    have hB_θnβ : traceForm D K (e θ) (e (neg β)) = 0 :=
      traceForm_chevalleySystem_eq_zero_of_add_ne_zero D K hne_θnβ
    rw [hvy1]
    simp only [traceForm_add_right, traceForm_sub_right, traceForm_smul_right, hB_ee_self, hB_eh,
      hB_θα, hB_θβ, hB_θnβ]
    ring
  have hbr_eθ_vy0 : ⁅e θ, D.adjointActionGL K (y 0) • e θ⁆ = (2 : K) • e θ - h θ := by
    rw [hvy0, lie_sub, lie_sub, lie_self, zero_sub]
    have h1 : ⁅e θ, h θ⁆ = -((2 : K) • e θ) := by
      rw [← lie_skew, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        lie_corootElem_chevalleySystem, RootPairing.pairing_same, Int.cast_ofNat,
        tmul_rat_smul, map_ofNat]
    have h2 : ⁅e θ, e (neg θ)⁆ = h θ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        t.lie_chevalleySystem_reflectionPerm_self ht θ]
      rfl
    rw [h1, h2]
    abel
  have hB_bracket_y :
      traceForm D K (e θ) ⁅D.adjointActionGL K (y 0) • e θ, D.adjointActionGL K (y 1) • e θ⁆ =
        (s : K) * c := by
    rw [← traceForm_lie_left, hbr_eθ_vy0, traceForm_sub_left, traceForm_smul_left, hB_eθ_vy1,
      mul_zero, zero_sub, hvy1]
    simp only [traceForm_add_right, traceForm_sub_right, traceForm_smul_right, hB_he, hB_hθhβ]
    ring
  refine ⟨?_, ?_⟩
  · rw [eval_contactPolyQ D K θ y]
    change (((y 0 : GL (Fin D.dim) K).val.det * (y 1 : GL (Fin D.dim) K).val.det) ^ 2) *
      (traceForm D K (e θ) (D.adjointActionGL K (y 0) • e θ) *
        traceForm D K (e θ) (D.adjointActionGL K (y 1) • e θ) *
        traceForm D K (D.adjointActionGL K (y 0) • e θ) (D.adjointActionGL K (y 1) • e θ)) = 0
    rw [hB_eθ_vy1, mul_zero, zero_mul, mul_zero]
  · rw [eval_contactPolyP D K θ y]
    change (((y 0 : GL (Fin D.dim) K).val.det * (y 1 : GL (Fin D.dim) K).val.det) ^ 2) *
      (traceForm D K (e θ)
        ⁅D.adjointActionGL K (y 0) • e θ, D.adjointActionGL K (y 1) • e θ⁆) ^ 2 ≠ 0
    rw [hB_bracket_y]
    have hdet2 : ((y 0 : GL (Fin D.dim) K).val.det * (y 1 : GL (Fin D.dim) K).val.det) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (det_points_ne_zero D K (y 0)) (det_points_ne_zero D K (y 1)))
    exact mul_ne_zero hdet2 (pow_ne_zero 2 (mul_ne_zero (Int.cast_ne_zero.mpr hs_ne) hc_ne))

/-- **Uniform contact-parabolic obstruction for simply-laced types (`E₆(2)`, `E₇(1)`, `E₈(8)`)**:
over an algebraically closed field `K` of characteristic `0`, if `t` is simply laced, `θ` is a
root equal to the fundamental weight `ω_{i₀}`, and `θ = α_{i₀} + β` for a root `β`, then the
symmetric double flag for `J = {i₀}ᶜ` is NOT Lie-spherical. -/
theorem not_isLieSphericalDoubleFlag_of_simplyLaced_contact
    {t : DynkinType} {ht : t.Valid} (hs : t.IsSimplyLaced)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i₀ : Fin t.rank) (θ β : Fin t.numRoots)
    (hθ : (t.simplyConnectedRootDatum ht).root θ = Pi.single i₀ 1)
    (hadd : (t.simplyConnectedRootDatum ht).root θ =
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i₀) +
        (t.simplyConnectedRootDatum ht).root β) :
    ¬ t.IsLieSphericalDoubleFlag ht K ({i₀}ᶜ) := by
  let D : ChevalleyDatum t ht := t.geckChevalleyDatum ht
  let R := t.simplyConnectedRootDatum ht
  let α := t.simpleIndex ht i₀
  let x : Fin 2 → D.points K :=
    ![D.rootSubgroupPoints (R.reflectionPerm θ θ) K (Multiplicative.ofAdd (1 : K)),
      D.rootSubgroupPoints (R.reflectionPerm θ θ) K (Multiplicative.ofAdd (2 : K))]
  let y : Fin 2 → D.points K :=
    ![D.rootSubgroupPoints (R.reflectionPerm θ θ) K (Multiplicative.ofAdd (1 : K)),
      D.rootSubgroupPoints (R.reflectionPerm β β) K (Multiplicative.ofAdd (1 : K)) *
        D.rootSubgroupPoints (R.reflectionPerm α α) K (Multiplicative.ofAdd (1 : K))]
  have hxQ_ne := contact_eval_x_Q_ne_zero D K θ
  obtain ⟨hyQ, hyP_ne⟩ := contact_eval_y_P_Q hs D K i₀ θ β hadd
  refine D.not_isLieSphericalDoubleFlag_of_rationalInvariant K ({i₀}ᶜ)
    (contactPolyP D K θ) (contactPolyQ D K θ)
    (contactPoly_invariant hs D K i₀ θ hθ) x y hxQ_ne ?_
  rw [hyQ, mul_zero]
  exact (mul_ne_zero hyP_ne hxQ_ne).symm

end ContactObstruction

end TauCeti.DynkinType
