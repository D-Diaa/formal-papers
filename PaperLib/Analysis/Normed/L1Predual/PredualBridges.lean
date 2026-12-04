/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.FourBall
public import PaperLib.Analysis.Normed.L1Predual.BallIntersection
public import PaperLib.Analysis.Normed.L1Predual.CompactExtensionCore1
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ExtremallyDisconnected

import PaperLib.Analysis.Normed.BanachLattice.DualDedekind
import PaperLib.Analysis.Normed.InjectiveBanach.GoodnerKelley
import PaperLib.Analysis.Normed.L1Predual.FourBallSplit
import PaperLib.Analysis.Normed.LindenstraussSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Lindenstrauss Predual Bridges: Extension Properties, Ball Intersections, and Stonean Biduals

This module establishes the standard-Lean-axioms structural bridges connecting the isometric
$L_1$-predual property (`PaperLib.Analysis.Normed.L1Predual.IsL1Predual`), Lindenstrauss's
operator extension properties (`HasDoubleDualOperatorExtension` and
`HasFiniteDimExtensionProperty`), the $4$-ball and almost $(n, 2)$-ball intersection properties,
the binary intersection property (`HasBinaryIP`) of the bidual $X^{**}$, and the
Goodner–Kelley–Hasumi representation $X^{**} \simeq C(K, \mathbb{R})$ on a compact Hausdorff
extremally disconnected space $K$.

## Main declarations

* `PaperLib.Analysis.Normed.L1Predual.hasDoubleDualOperatorExtension_of_isL1Predual`: every
  real $L_1$-predual satisfies `HasDoubleDualOperatorExtension.{u, v} X` across arbitrary domain
  universes `v` via Dedekind completeness and the order-unit ball characterization of
  `OrderedDual (Lp ℝ 1 μ)` together with Nachbin's extension theorem.
* `PaperLib.Analysis.Normed.L1Predual.hasFourBallIntersectionProperty_of_isL1Predual`: every
  complete real $L_1$-predual satisfies `HasFourBallIntersectionProperty X`.
* `hasFiniteDimExtensionProperty_of_hasDoubleDualOperatorExtension`:
  `HasDoubleDualOperatorExtension.{u, v} X` implies `HasFiniteDimExtensionProperty.{u, w} X`
  across arbitrary domain universes via local complementation of `X` in `X**` and universe
  transport.
* `hasBinaryIP_doubleDual_of_forall_hasAlmostBallIntersectionProperty`:
  if `X` satisfies the almost $(n, 2)$-ball intersection property for every `n : ℕ`, then its
  bidual `StrongDual ℝ (StrongDual ℝ X)` satisfies `HasBinaryIP`, proved via the Principle of
  Local Reflexivity, Hahn–Banach extension, and weak-$*$ compactness.
* `exists_extremallyDisconnected_doubleDual_equiv_of_forall_almost`:
  if `X` satisfies the almost $(n, 2)$-ball intersection property for every `n : ℕ`, then
  `StrongDual ℝ (StrongDual ℝ X)` is `1`-injective and hence linearly isometrically isomorphic to
  `C(K, ℝ)` for a compact Hausdorff extremally disconnected space `K`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  Theorem 6.1, doi:10.1090/memo/0048.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Springer, 1974,
  doi:10.1007/978-3-642-65762-7.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  doi:10.1007/978-3-642-66557-8.
-/

public section

open MeasureTheory Metric Set
open PaperLib.Analysis.L1Predual
open PaperLib.Analysis.Normed.L1Predual
open PaperLib.Analysis.Normed.L1Predual.BallIntersection
open PaperLib.Analysis.Normed.L1Predual.CompactExtension

universe u v w

namespace PaperLib

namespace Analysis.Normed.L1Predual

section BidualOperatorExtension

private noncomputable def strongDualCongrLocal
    {A B : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) : StrongDual ℝ A ≃ₗᵢ[ℝ] StrongDual ℝ B :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f ↦ f.comp e.symm.toLinearIsometry.toContinuousLinearMap
      invFun := fun g ↦ g.comp e.toLinearIsometry.toContinuousLinearMap
      left_inv := fun f ↦ ContinuousLinearMap.ext fun x ↦ by simp
      right_inv := fun g ↦ ContinuousLinearMap.ext fun y ↦ by simp
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    (fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun y ↦ by
      change ‖f (e.symm y)‖ ≤ ‖f‖ * ‖y‖
      simpa only [e.symm.norm_map] using f.le_opNorm (e.symm y))
    (fun g ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ by
      change ‖g (e x)‖ ≤ ‖g‖ * ‖x‖
      simpa only [e.norm_map] using g.le_opNorm (e x))

private lemma hasBinaryIP_orderedDual_of_hasALNorm
    (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z] [HasALNorm Z] :
    BallIntersection.HasBinaryIP (OrderedDual Z) := by
  intro ι c r hpair
  by_cases hι : IsEmpty ι
  · exact ⟨0, mem_iInter.mpr fun i ↦ isEmptyElim i⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    obtain ⟨hr, hdist⟩ := BallIntersection.pairwiseIntersectingBalls_iff.mp hpair
    let e : OrderedDual Z := OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := Z))
    have hle : ∀ i j : ι, c i - r i • e ≤ c j + r j • e := fun i j ↦ by
      have hnorm : ‖c i - c j‖ ≤ r i + r j := by
        simpa only [dist_eq_norm] using hdist i j
      have hord :=
        ((OrderedDual.norm_le_iff_smul_alNormFunctional_le (add_nonneg (hr i) (hr j))).mp hnorm).2
      rw [add_smul] at hord
      exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add'.mp hord).trans_eq (by abel))
    let S : Set (OrderedDual Z) := Set.range (fun i : ι ↦ c i - r i • e)
    have hSne : S.Nonempty := ⟨c i₀ - r i₀ • e, i₀, rfl⟩
    have hSbdd : BddAbove S := ⟨c i₀ + r i₀ • e, by
      rintro _ ⟨i, rfl⟩
      exact hle i i₀⟩
    obtain ⟨Ψ, hΨ⟩ := OrderedDual.exists_isLUB_of_bddAbove hSne hSbdd
    refine ⟨Ψ, mem_iInter.mpr fun i ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    refine (OrderedDual.norm_le_iff_smul_alNormFunctional_le (hr i)).mpr ⟨?_, ?_⟩
    · have h1 : c i - r i • e ≤ Ψ := hΨ.1 ⟨i, rfl⟩
      exact neg_le_sub_iff_le_add'.mpr (sub_le_iff_le_add'.mp h1)
    · have h2 : Ψ ≤ c i + r i • e := hΨ.2 (by
        rintro _ ⟨k, rfl⟩
        exact hle k i)
      exact sub_le_iff_le_add'.mpr h2

/-- Every real $L_1$-predual `X : Type u` satisfies
`PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension` for bounded operators between
Banach spaces in any universe `v`. -/
theorem hasDoubleDualOperatorExtension_of_isL1Predual
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : PaperLib.Analysis.Normed.L1Predual.IsL1Predual X) :
    PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension.{u, v} X := by
  obtain ⟨α, mα, μ, ⟨U⟩⟩ := hX
  let _ : MeasurableSpace α := mα
  let V : StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] OrderedDual (Lp ℝ 1 μ) :=
    (strongDualCongrLocal U).trans OrderedDual.toOrderedDual
  have hBin : BallIntersection.HasBinaryIP (StrongDual ℝ (StrongDual ℝ X)) :=
    (hasBinaryIP_orderedDual_of_hasALNorm (Lp ℝ 1 μ)).of_linearIsometryEquiv V
  intro Y Z _ _ _ _ _ _ ι T
  let M : Subspace ℝ Z := LinearMap.range ι.toLinearMap
  let e : Y ≃ₗᵢ[ℝ] M := ι.equivRange
  let T₀ : M →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    T.comp e.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨T_hat, hT_hat_ext, hT_hat_norm⟩ :=
    BallIntersection.exists_extension_of_hasBinaryIP.{u, v} hBin M T₀
  have hT₀_norm : ‖T₀‖ = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun m ↦ ?_
      change ‖T (e.symm m)‖ ≤ ‖T‖ * ‖m‖
      simpa only [e.symm.norm_map] using T.le_opNorm (e.symm m)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T₀) fun y ↦ ?_
      have hy : T y = T₀ (e y) := by
        change T y = T (e.symm (e y))
        rw [e.symm_apply_apply]
      rw [hy]
      simpa only [e.norm_map] using T₀.le_opNorm (e y)
  refine ⟨T_hat, ?_, hT_hat_norm.trans hT₀_norm⟩
  ext y f
  have hm := hT_hat_ext (e y)
  have hmem : (e y : Z) = ι y := rfl
  have hT₀y : T₀ (e y) = T y := by
    change T (e.symm (e y)) = T y
    rw [e.symm_apply_apply]
  change (T_hat (ι y)) f = T y f
  rw [← hmem, hm, hT₀y]

end BidualOperatorExtension

section FourBallOfL1Predual

/-- Every complete real $L_1$-predual satisfies `HasFourBallIntersectionProperty`. -/
theorem hasFourBallIntersectionProperty_of_isL1Predual
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : PaperLib.Analysis.Normed.L1Predual.IsL1Predual X) :
    PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty X := by
  have hL : NormedSpace.IsLindenstraussSpace X := by
    rw [NormedSpace.isLindenstraussSpace_iff]
    rw [PaperLib.Analysis.Normed.L1Predual.isL1Predual_def] at hX
    exact hX
  intro x r hpair
  have hinter : ∀ i ∈ (Set.univ : Set (Fin 4)), ∀ j ∈ (Set.univ : Set (Fin 4)),
      (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij
      let k : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hik : i ≠ k := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [k] at hval
        omega
      obtain ⟨w, hwi, -⟩ := hpair i k hik
      have hri : 0 ≤ r i := dist_nonneg.trans (mem_closedBall.mp hwi)
      exact ⟨x i, mem_closedBall_self hri, mem_closedBall_self hri⟩
    · exact hpair i j hij
  obtain ⟨z, hz⟩ := hL.nonempty_biInter_closedBall_of_isCompact_image
    (Set.finite_univ.image x).isCompact hinter
  exact ⟨z, mem_iInter.mpr fun i ↦ mem_iInter₂.mp hz i (Set.mem_univ i)⟩

end FourBallOfL1Predual

section DoubleDualToFinDim

private lemma hasFiniteDimExtensionProperty_of_linearIsometryEquiv
    {X : Type u} {Y : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y)
    (hY : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, u} Y) :
    PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, u} X := by
  intro Z V _ _ _ _ _ _ ι T hZ hV ε hε
  let T' : Z →L[ℝ] Y := e.toLinearIsometry.toContinuousLinearMap.comp T
  have hT'_norm : ‖T'‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦ ?_
    change ‖e (T z)‖ ≤ ‖T‖ * ‖z‖
    rw [e.norm_map]
    exact T.le_opNorm z
  obtain ⟨S_hat, hS_ext, hS_norm⟩ := hY Z V ι T' hZ hV ε hε
  let T_hat : V →L[ℝ] X := e.symm.toLinearIsometry.toContinuousLinearMap.comp S_hat
  have hT_hat_norm : ‖T_hat‖ ≤ ‖S_hat‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S_hat) fun v ↦ ?_
    change ‖e.symm (S_hat v)‖ ≤ ‖S_hat‖ * ‖v‖
    rw [e.symm.norm_map]
    exact S_hat.le_opNorm v
  refine ⟨T_hat, ?_, ?_⟩
  · ext z
    have hz := congrArg (fun L : Z →L[ℝ] Y ↦ L z) hS_ext
    change e.symm (S_hat (ι z)) = T z
    have hS : S_hat (ι z) = e (T z) := hz
    rw [hS, e.symm_apply_apply]
  · calc ‖T_hat‖
      _ ≤ ‖S_hat‖ := hT_hat_norm
      _ ≤ (1 + ε) * ‖T'‖ := hS_norm
      _ ≤ (1 + ε) * ‖T‖ := mul_le_mul_of_nonneg_left hT'_norm (by linarith)

/-- Lindenstrauss's bidual bounded operator extension property implies the finite-dimensional
extension property across arbitrary domain universes. -/
theorem hasFiniteDimExtensionProperty_of_hasDoubleDualOperatorExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension.{u, v} X) :
    PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, w} X := by
  have hdd_v : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, v}
      (StrongDual ℝ (StrongDual ℝ X)) :=
    hX.hasFiniteDimExtensionProperty_doubleDual
  have hdd_u : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, u}
      (StrongDual ℝ (StrongDual ℝ X)) :=
    hasFiniteDimExtensionProperty_of_univ.{u, v, u} hdd_v
  let j := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
  let Y : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range j.toLinearMap
  have hY_loc : PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented Y :=
    PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_range_inclusionInDoubleDual X
  have hY_fin : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, u} Y :=
    hY_loc.hasFiniteDimExtensionProperty hdd_u
  have hX_u : PaperLib.Analysis.Normed.L1Predual.HasFiniteDimExtensionProperty.{u, u} X :=
    hasFiniteDimExtensionProperty_of_linearIsometryEquiv j.equivRange hY_fin
  exact hasFiniteDimExtensionProperty_of_univ.{u, u, w} hX_u

end DoubleDualToFinDim

section DoubleDualBinaryIP

private lemma nonempty_biInter_closedBall_doubleDual_of_finset
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n : ℕ, CompactExtension.HasAlmostBallIntersectionProperty X n)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ι → StrongDual ℝ (StrongDual ℝ X)) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hdist : ∀ i j, ‖c i - c j‖ ≤ r i + r j) :
    (⋂ i ∈ s, Metric.closedBall (c i) (r i)).Nonempty := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs
  let K : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (c i₀) (r i₀ + 1)
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall (c i₀) (r i₀ + 1)
  have hK_closed : IsClosed K := WeakDual.isClosed_closedBall (c i₀) (r i₀ + 1)
  let I := { F : Submodule ℝ (StrongDual ℝ X) // FiniteDimensional ℝ F } × { ε : ℝ // 0 < ε }
  have _ : Nonempty I := ⟨(⟨⊥, inferInstance⟩, ⟨1, zero_lt_one⟩)⟩
  let A : I → Set (WeakDual ℝ (StrongDual ℝ X)) := fun p ↦
    K ∩ ⋂ i ∈ s, ⋂ g ∈ p.1.1,
      { Φ : WeakDual ℝ (StrongDual ℝ X) | |Φ g - c i g| ≤ (r i + p.2.1) * ‖g‖ }
  have hA_closed : ∀ p : I, IsClosed (A p) := fun p ↦ by
    refine hK_closed.inter (isClosed_biInter fun i _ ↦ isClosed_biInter fun g _ ↦ ?_)
    exact isClosed_le ((WeakDual.eval_continuous g).sub continuous_const).abs continuous_const
  have hA_compact : ∀ p : I, IsCompact (A p) := fun p ↦
    hK_compact.of_isClosed_subset (hA_closed p) Set.inter_subset_left
  have hA_dir : Directed (· ⊇ ·) A := by
    rintro ⟨⟨F₁, hF₁⟩, ⟨ε₁, hε₁⟩⟩ ⟨⟨F₂, hF₂⟩, ⟨ε₂, hε₂⟩⟩
    have _ : FiniteDimensional ℝ F₁ := hF₁
    have _ : FiniteDimensional ℝ F₂ := hF₂
    refine ⟨(⟨F₁ ⊔ F₂, Submodule.finiteDimensional_sup F₁ F₂⟩,
      ⟨min ε₁ ε₂, lt_min hε₁ hε₂⟩), ?_, ?_⟩
    · intro Φ hΦ
      refine ⟨hΦ.1, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mpr fun g hg ↦ ?_⟩
      have hg_le : |Φ g - c i g| ≤ (r i + min ε₁ ε₂) * ‖g‖ :=
        mem_iInter₂.mp (mem_iInter₂.mp hΦ.2 i hi) g (Submodule.mem_sup_left hg)
      have hmin : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
      change |Φ g - c i g| ≤ (r i + ε₁) * ‖g‖
      exact hg_le.trans (mul_le_mul_of_nonneg_right (add_le_add_right hmin _) (norm_nonneg g))
    · intro Φ hΦ
      refine ⟨hΦ.1, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mpr fun g hg ↦ ?_⟩
      have hg_le : |Φ g - c i g| ≤ (r i + min ε₁ ε₂) * ‖g‖ :=
        mem_iInter₂.mp (mem_iInter₂.mp hΦ.2 i hi) g (Submodule.mem_sup_right hg)
      have hmin : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
      change |Φ g - c i g| ≤ (r i + ε₂) * ‖g‖
      exact hg_le.trans (mul_le_mul_of_nonneg_right (add_le_add_right hmin _) (norm_nonneg g))
  have hA_nonempty : ∀ p : I, (A p).Nonempty := by
    rintro ⟨⟨F, hF⟩, ⟨ε, hε⟩⟩
    have _ : FiniteDimensional ℝ F := hF
    let ε' : ℝ := min ε 1
    have hε'pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hε'_le_one : ε' ≤ 1 := min_le_right _ _
    let R : ℝ := 1 + ∑ i ∈ s, r i
    have hR_pos : 0 < R := by
      have hsum : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg fun i _ ↦ hr i
      linarith
    have hr_le_R : ∀ i ∈ s, r i ≤ R := fun i hi ↦ by
      have hle : r i ≤ ∑ j ∈ s, r j := Finset.single_le_sum (fun j _ ↦ hr j) hi
      linarith
    let η : ℝ := ε' / (2 * R)
    have hη_pos : 0 < η := div_pos hε'pos (by positivity)
    let δ : ℝ := ε' / 2
    have hδ_pos : 0 < δ := half_pos hε'pos
    let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) :=
      Submodule.span ℝ (c '' (s : Set ι))
    have _ : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image c)
    obtain ⟨T, hT_norm, hT_match, -⟩ :=
      LinearIsometry.exists_continuousLinearMap_of_doubleDual (𝕜 := ℝ) (E := X) (V := V)
        V.subtypeₗᵢ F hη_pos
    let e := s.equivFin
    let idx : Fin s.card → ι := fun k ↦ (e.symm k).1
    have hidx_mem : ∀ k : Fin s.card, idx k ∈ s := fun k ↦ (e.symm k).2
    let vOf : ∀ i ∈ s, V := fun i hi ↦ ⟨c i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    let x : Fin s.card → X := fun k ↦ T (vOf (idx k) (hidx_mem k))
    let r' : Fin s.card → ℝ := fun k ↦ (1 + η) * r (idx k)
    have hr' : ∀ k, 0 ≤ r' k := fun k ↦ mul_nonneg (by linarith) (hr (idx k))
    have hpair_x : ∀ k₁ k₂ : Fin s.card, ‖x k₁ - x k₂‖ ≤ r' k₁ + r' k₂ := fun k₁ k₂ ↦ by
      calc ‖x k₁ - x k₂‖
        _ = ‖T (vOf (idx k₁) (hidx_mem k₁) - vOf (idx k₂) (hidx_mem k₂))‖ := by
            rw [map_sub]
        _ ≤ (1 + η) * ‖vOf (idx k₁) (hidx_mem k₁) - vOf (idx k₂) (hidx_mem k₂)‖ :=
            (hT_norm _).2
        _ = (1 + η) * ‖c (idx k₁) - c (idx k₂)‖ := rfl
        _ ≤ (1 + η) * (r (idx k₁) + r (idx k₂)) :=
            mul_le_mul_of_nonneg_left (hdist (idx k₁) (idx k₂)) (by linarith)
        _ = r' k₁ + r' k₂ := by simp only [r']; ring
    obtain ⟨z, hz⟩ :=
      (CompactExtension.hasAlmostBallIntersectionProperty_iff_norm.mp (hX s.card))
        x r' hr' hpair_x δ hδ_pos
    have hz_close : ∀ (i : ι) (hi : i ∈ s), ‖z - T (vOf i hi)‖ ≤ r i + ε' := fun i hi ↦ by
      have hk := hz (e ⟨i, hi⟩)
      have hidx_eq : idx (e ⟨i, hi⟩) = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
      have hTx_eq : x (e ⟨i, hi⟩) = T (vOf i hi) := by
        dsimp only [x]
        congr 1
        exact Subtype.ext (congrArg c hidx_eq)
      have hr'_eq : r' (e ⟨i, hi⟩) = (1 + η) * r i := by
        simp only [r', hidx_eq]
      rw [hTx_eq, hr'_eq] at hk
      have hηr : η * r i ≤ ε' / 2 := by
        calc η * r i
          _ ≤ (ε' / (2 * R)) * R := mul_le_mul_of_nonneg_left (hr_le_R i hi) hη_pos.le
          _ = ε' / 2 := by field_simp [hR_pos.ne']
      have hexp : (1 + η) * r i + δ = r i + (η * r i + ε' / 2) := by
        dsimp only [δ]; ring
      linarith
    let φ : StrongDual ℝ F :=
      (NormedSpace.inclusionInDoubleDual ℝ X z - c i₀).comp F.subtypeL
    have hφ_norm : ‖φ‖ ≤ r i₀ + ε' := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hr i₀]) fun g ↦ ?_
      have hgi₀ : g.1 (T (vOf i₀ hi₀)) = c i₀ g.1 := hT_match (vOf i₀ hi₀) g.1 g.2
      have hval : φ g = g.1 (z - T (vOf i₀ hi₀)) := by
        change g.1 z - c i₀ g.1 = g.1 (z - T (vOf i₀ hi₀))
        rw [map_sub, hgi₀]
      rw [hval]
      calc ‖g.1 (z - T (vOf i₀ hi₀))‖
        _ ≤ ‖g.1‖ * ‖z - T (vOf i₀ hi₀)‖ := g.1.le_opNorm _
        _ ≤ ‖g‖ * (r i₀ + ε') :=
            mul_le_mul_of_nonneg_left (hz_close i₀ hi₀) (norm_nonneg g)
        _ = (r i₀ + ε') * ‖g‖ := mul_comm _ _
    obtain ⟨Ψ₀, hΨ₀_ext, hΨ₀_norm⟩ := exists_extension_norm_eq F φ
    let Ψ : StrongDual ℝ (StrongDual ℝ X) := c i₀ + Ψ₀
    let Φ : WeakDual ℝ (StrongDual ℝ X) := StrongDual.toWeakDual Ψ
    refine ⟨Φ, ?_, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mpr fun g hg ↦ ?_⟩
    · change WeakDual.toStrongDual Φ ∈ Metric.closedBall (c i₀) (r i₀ + 1)
      rw [StrongDual.toStrongDual_toWeakDual, mem_closedBall, dist_eq_norm]
      have hsub : Ψ - c i₀ = Ψ₀ := add_sub_cancel_left (c i₀) Ψ₀
      rw [hsub, hΨ₀_norm]
      exact hφ_norm.trans (by linarith)
    · have hg_eval : Φ g = g z := by
        change c i₀ g + Ψ₀ ((⟨g, hg⟩ : F) : StrongDual ℝ X) = g z
        rw [hΨ₀_ext ⟨g, hg⟩]
        change c i₀ g + (g z - c i₀ g) = g z
        ring
      have hgi : g (T (vOf i hi)) = c i g := hT_match (vOf i hi) g hg
      change |Φ g - c i g| ≤ (r i + ε) * ‖g‖
      rw [hg_eval, ← hgi, ← map_sub]
      calc |g (z - T (vOf i hi))|
        _ = ‖g (z - T (vOf i hi))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖z - T (vOf i hi)‖ := g.le_opNorm _
        _ ≤ ‖g‖ * (r i + ε') := mul_le_mul_of_nonneg_left (hz_close i hi) (norm_nonneg g)
        _ ≤ ‖g‖ * (r i + ε) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg g)
        _ = (r i + ε) * ‖g‖ := mul_comm _ _
  obtain ⟨Φ, hΦ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hA_dir hA_nonempty hA_compact hA_closed
  refine ⟨WeakDual.toStrongDual Φ, mem_iInter₂.mpr fun i hi ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (hr i) fun g ↦ ?_
  change |Φ g - c i g| ≤ r i * ‖g‖
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let Fg : Submodule ℝ (StrongDual ℝ X) := Submodule.span ℝ {g}
  have hFg : FiniteDimensional ℝ Fg := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton g)
  let p : I := (⟨Fg, hFg⟩, ⟨δ / (‖g‖ + 1), by positivity⟩)
  have hΦp := mem_iInter₂.mp (mem_iInter₂.mp (mem_iInter.mp hΦ p).2 i hi) g
    (Submodule.subset_span (Set.mem_singleton g))
  have hδg : (δ / (‖g‖ + 1)) * ‖g‖ ≤ δ := by
    calc (δ / (‖g‖ + 1)) * ‖g‖
      _ ≤ (δ / (‖g‖ + 1)) * (‖g‖ + 1) := by gcongr; linarith
      _ = δ := div_mul_cancel₀ δ (by positivity)
  calc |Φ g - c i g|
    _ ≤ (r i + δ / (‖g‖ + 1)) * ‖g‖ := hΦp
    _ = r i * ‖g‖ + (δ / (‖g‖ + 1)) * ‖g‖ := by ring
    _ ≤ r i * ‖g‖ + δ := by linarith

/-- If a real normed space `X` satisfies the almost `(n, 2)`-ball intersection property for every
`n : ℕ`, then its bidual `StrongDual ℝ (StrongDual ℝ X)` satisfies the binary intersection
property (`HasBinaryIP`). -/
theorem hasBinaryIP_doubleDual_of_forall_hasAlmostBallIntersectionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n : ℕ,
      PaperLib.Analysis.Normed.L1Predual.CompactExtension.HasAlmostBallIntersectionProperty X n) :
    PaperLib.Analysis.Normed.L1Predual.BallIntersection.HasBinaryIP
      (StrongDual ℝ (StrongDual ℝ X)) := by
  classical
  intro ι c r hpair
  by_cases hι : IsEmpty ι
  · exact ⟨0, mem_iInter.mpr fun i ↦ isEmptyElim i⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    obtain ⟨hr, hdist_raw⟩ := BallIntersection.pairwiseIntersectingBalls_iff.mp hpair
    have hdist : ∀ i j : ι, ‖c i - c j‖ ≤ r i + r j := fun i j ↦ by
      simpa only [dist_eq_norm] using hdist_raw i j
    let K₀ : Set (WeakDual ℝ (StrongDual ℝ X)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (c i₀) (r i₀)
    have hK₀_compact : IsCompact K₀ := WeakDual.isCompact_closedBall (c i₀) (r i₀)
    let t : Finset ι → Set (WeakDual ℝ (StrongDual ℝ X)) := fun s ↦
      K₀ ∩ ⋂ i ∈ s, WeakDual.toStrongDual ⁻¹' Metric.closedBall (c i) (r i)
    have ht_closed : ∀ s : Finset ι, IsClosed (t s) := fun s ↦
      (WeakDual.isClosed_closedBall (c i₀) (r i₀)).inter
        (isClosed_biInter fun i _ ↦ WeakDual.isClosed_closedBall (c i) (r i))
    have ht_compact : ∀ s : Finset ι, IsCompact (t s) := fun s ↦
      hK₀_compact.of_isClosed_subset (ht_closed s) Set.inter_subset_left
    have ht_dir : Directed (· ⊇ ·) t := fun s₁ s₂ ↦ by
      refine ⟨s₁ ∪ s₂, ?_, ?_⟩
      · intro Φ ⟨h0, hs⟩
        exact ⟨h0, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hs i (Finset.mem_union_left s₂ hi)⟩
      · intro Φ ⟨h0, hs⟩
        exact ⟨h0, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hs i (Finset.mem_union_right s₁ hi)⟩
    have ht_nonempty : ∀ s : Finset ι, (t s).Nonempty := fun s ↦ by
      obtain ⟨Ψ, hΨ⟩ := nonempty_biInter_closedBall_doubleDual_of_finset
        hX (insert i₀ s) (Finset.insert_nonempty i₀ s) c r hr hdist
      refine ⟨StrongDual.toWeakDual Ψ, ?_, mem_iInter₂.mpr fun i hi ↦ ?_⟩
      · change WeakDual.toStrongDual (StrongDual.toWeakDual Ψ) ∈ Metric.closedBall (c i₀) (r i₀)
        rw [StrongDual.toStrongDual_toWeakDual]
        exact mem_iInter₂.mp hΨ i₀ (Finset.mem_insert_self i₀ s)
      · change WeakDual.toStrongDual (StrongDual.toWeakDual Ψ) ∈ Metric.closedBall (c i) (r i)
        rw [StrongDual.toStrongDual_toWeakDual]
        exact mem_iInter₂.mp hΨ i (Finset.mem_insert_of_mem hi)
    obtain ⟨Φ, hΦ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t ht_dir ht_nonempty ht_compact ht_closed
    refine ⟨WeakDual.toStrongDual Φ, mem_iInter.mpr fun i ↦ ?_⟩
    exact mem_iInter₂.mp (mem_iInter.mp hΦ {i}).2 i (Finset.mem_singleton_self i)

end DoubleDualBinaryIP

end Analysis.Normed.L1Predual

section GoodnerKelleyBridge

open PaperLib.Analysis.Normed.L1Predual.BallIntersection

private lemma doubleDualEquivOfHasBinaryIP
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hBin : HasBinaryIP X) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (_ : T2Space K) (_ : ExtremallyDisconnected K),
      Nonempty (X ≃ₗᵢ[ℝ] C(K, ℝ)) := by
  have hInj : NormedSpace.IsLambdaInjective ℝ 1 X := by
    rw [NormedSpace.isLambdaInjective_def]
    refine ⟨le_rfl, inferInstance, fun F _ _ _ E _ T ↦ ?_⟩
    obtain ⟨T', hT'ext, hT'norm⟩ := exists_extension_of_hasBinaryIP.{u, u} hBin E T
    exact ⟨T', hT'ext, by rw [one_mul, hT'norm]⟩
  exact NormedSpace.exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one hInj

end GoodnerKelleyBridge

namespace Analysis.Normed.L1Predual

/-- If a real normed space `X` satisfies the almost `(n, 2)`-ball intersection property for every
`n : ℕ`, then its bidual `StrongDual ℝ (StrongDual ℝ X)` is `1`-injective and hence linearly
isometrically isomorphic to `C(K, ℝ)` for some compact Hausdorff extremally disconnected space
`K`. -/
theorem exists_extremallyDisconnected_doubleDual_equiv_of_forall_almost
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n : ℕ,
      PaperLib.Analysis.Normed.L1Predual.CompactExtension.HasAlmostBallIntersectionProperty X n) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (_ : T2Space K) (_ : ExtremallyDisconnected K),
      Nonempty (StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] C(K, ℝ)) :=
  doubleDualEquivOfHasBinaryIP
    (hasBinaryIP_doubleDual_of_forall_hasAlmostBallIntersectionProperty hX)

end Analysis.Normed.L1Predual

end PaperLib

end
