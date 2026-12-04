module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent

import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Universal-Cover Lifts, Lifted Canonical Coordinates, and Orientation Covers

This module develops the universal-cover infrastructure on `EuclideanTorus n` needed for the
Franks–Manning–Hiraide classification theorem:

1. Unique lifting of continuous maps and homeomorphisms of `EuclideanTorus n` to
   `EuclideanSpace ℝ (Fin n)`, extraction of the induced integer matrix `M ∈ M_n(ℤ)` (with
   `|det A| = 1` for homeomorphisms), bounded displacement from `euclideanMatrixCLM M`,
   uniform continuity, and homotopy to `toralEndo M`.
2. Lifting of two-sided expansivity, two-sided shadowing, uniform plaque contraction, finite-window
   separation, and a uniformly continuous, lattice-equivariant local bracket `[·, ·]` to `ℝ^n`.
3. Explicit index-1-or-2 sublattice covers associated to any `A`-invariant homomorphism
   `σ : (Fin n → ℤ) →+ ZMod 2`, producing an explicit matrix `P` with `det P ∈ {1, 2}` and a
   lifted topological Anosov homeomorphism `fHat : EuclideanTorus n ≃ₜ EuclideanTorus n` with matrix
   `B` satisfying `A * P = P * B`.

## Main declarations

- `Dynamics.existsUnique_toralMap_lift`, `Dynamics.existsUnique_toralLift_matrix`,
  `Dynamics.exists_toralHomeomorph_lift`, `Dynamics.toralLift_zpow_semiconj`,
  `Dynamics.toralLift_symm_equivariant`, `Dynamics.toralLift_pow_equivariant`,
  `Dynamics.toralLift_bounded_displacement`, `Dynamics.toralLift_uniformContinuous`,
  `Dynamics.toralMap_homotopic_toralEndo`.
- `Dynamics.isTwoSidedExpansiveWith_toralLift`, `Dynamics.hasTwoSidedShadowing_toralLift`,
  `Dynamics.exists_dist_lt_of_forall_abs_le_toralLift`,
  `Dynamics.exists_uniform_plaque_contraction_toralLift`, `Dynamics.exists_toralBracket`.
- `Dynamics.exists_index_le_two_sublattice_matrix`,
  `Dynamics.exists_sublattice_cover_toralAnosov`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Matrix Metric Set Topology

/-! ### 1. Universal-cover lifts and induced integer matrices -/

section UniversalCoverLifts

variable {n : ℕ}

/-- Every continuous map `g : 𝕋^n → 𝕋^n` lifts uniquely to a continuous map `gLift : E_n → E_n` once
the image of `0` is prescribed in the fibre over `g 0`. -/
theorem existsUnique_toralMap_lift (g : C(EuclideanTorus n, EuclideanTorus n))
    (y₀ : EuclideanSpace ℝ (Fin n)) (hy₀ : euclideanTorusMk n y₀ = g 0) :
    ∃! gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)),
      gLift 0 = y₀ ∧ euclideanTorusMk n ∘ gLift = g ∘ euclideanTorusMk n := by
  let f : C(EuclideanSpace ℝ (Fin n), EuclideanTorus n) :=
    g.comp ⟨euclideanTorusMk n, continuous_euclideanTorusMk n⟩
  have he : euclideanTorusMk n y₀ = f 0 := by simpa [f] using hy₀
  simpa [f, Function.comp_def] using
    (isCoveringMap_euclideanTorusMk n).existsUnique_continuousMap_lifts f 0 y₀ he

/-- Any continuous lift `gLift : E_n → E_n` of `g : 𝕋^n → 𝕋^n` is equivariant with respect to a
unique integer matrix `M : Matrix (Fin n) (Fin n) ℤ`. -/
theorem existsUnique_toralLift_matrix (g : C(EuclideanTorus n, EuclideanTorus n))
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hlift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x)) :
    ∃! M : Matrix (Fin n) (Fin n) ℤ,
      ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
        gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (M *ᵥ k) := by
  have hdiff_mem : ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      gLift (x + euclideanIntCastHom n k) - gLift x ∈ euclideanIntLattice n := fun k x ↦ by
    apply euclideanTorusMk_eq_iff.mp
    have hmk : euclideanTorusMk n (x + euclideanIntCastHom n k) = euclideanTorusMk n x :=
      euclideanTorusMk_eq_iff.mpr (by simp)
    rw [hlift, hlift, hmk]
  have hconst : ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      gLift (x + euclideanIntCastHom n k) - gLift x =
        gLift (euclideanIntCastHom n k) - gLift 0 := fun k x ↦ by
    let φ : EuclideanSpace ℝ (Fin n) → euclideanIntLattice n :=
      fun z ↦ ⟨gLift (z + euclideanIntCastHom n k) - gLift z, hdiff_mem k z⟩
    have hφ_cont : Continuous φ :=
      ((gLift.continuous.comp (continuous_id.add continuous_const)).sub
        gLift.continuous).subtype_mk _
    have hloc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous φ).mpr hφ_cont
    simpa [φ] using congrArg Subtype.val (hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ x) (Set.mem_univ 0))
  have hchoose : ∀ k : Fin n → ℤ, ∃ m : Fin n → ℤ,
      euclideanIntCastHom n m = gLift (euclideanIntCastHom n k) - gLift 0 := fun k ↦ by
    simpa using hdiff_mem k 0
  choose ψ hψ using hchoose
  have hψ_add : ∀ k₁ k₂ : Fin n → ℤ, ψ (k₁ + k₂) = ψ k₁ + ψ k₂ := fun k₁ k₂ ↦ by
    apply injective_euclideanIntCastHom n
    rw [map_add, hψ, hψ, hψ, map_add]
    have h1 := hconst k₂ (euclideanIntCastHom n k₁)
    let u := euclideanIntCastHom n k₁
    let v := euclideanIntCastHom n k₂
    change gLift (u + v) - gLift 0 = (gLift u - gLift 0) + (gLift v - gLift 0)
    calc gLift (u + v) - gLift 0
        = (gLift (u + v) - gLift u) + (gLift u - gLift 0) := by abel
      _ = (gLift v - gLift 0) + (gLift u - gLift 0) := by rw [h1]
      _ = (gLift u - gLift 0) + (gLift v - gLift 0) := by abel
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ ψ (Pi.single j 1) i
  have hM_mulVec : ∀ k : Fin n → ℤ, M *ᵥ k = ψ k := fun k ↦ by
    let hψ_hom : (Fin n → ℤ) →+ (Fin n → ℤ) :=
      { toFun := ψ
        map_zero' := by
          apply injective_euclideanIntCastHom n
          rw [map_zero, hψ, map_zero, sub_self]
        map_add' := hψ_add }
    let hlin : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := hψ_hom.toIntLinearMap
    have hk : k = ∑ j : Fin n, k j • Pi.single j (1 : ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    ext i
    have hlin_k : ψ k = hlin (∑ j : Fin n, k j • Pi.single j (1 : ℤ)) := by
      conv_lhs => rw [hk]
      rfl
    rw [hlin_k, map_sum]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      M, Matrix.of_apply, mul_comm]
    rfl
  refine ⟨M, fun x k ↦ ?_, fun M' hM' ↦ ?_⟩
  · rw [hM_mulVec k, hψ k, ← hconst k x, add_sub_cancel]
  · ext i j
    have h1 := hM' 0 (Pi.single j 1)
    have h2 : gLift (0 + euclideanIntCastHom n (Pi.single j 1)) =
        gLift 0 + euclideanIntCastHom n (M *ᵥ Pi.single j 1) := by
      rw [hM_mulVec, hψ, zero_add, add_sub_cancel]
    have h3 : euclideanIntCastHom n (M' *ᵥ Pi.single j 1) =
        euclideanIntCastHom n (M *ᵥ Pi.single j 1) :=
      add_left_cancel (h1.symm.trans h2)
    have h4 := congrFun (injective_euclideanIntCastHom n h3) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h4

/-- Equivalent form of lattice equivariance using `euclideanMatrixCLM`. -/
lemma toralLift_equivariant_clm {gLift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℤ}
    (heq : ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (M *ᵥ k))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    gLift (x + euclideanIntCastHom n k) =
      gLift x + euclideanMatrixCLM M (euclideanIntCastHom n k) := by
  rw [euclideanMatrixCLM_euclideanIntCastHom, heq]

private lemma isCompact_euclideanBox (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x.ofLp i ∈ Set.Icc a b} := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc a b) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x.ofLp i ∈ Set.Icc a b} =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc a b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [himg]
  exact hpi.image (PiLp.continuous_toLp 2 _)

/-- Every lift `gLift` of a continuous toral map has bounded displacement from
`euclideanMatrixCLM M`. -/
theorem toralLift_bounded_displacement
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℤ)
    (heq : ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (M *ᵥ k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gLift x - euclideanMatrixCLM M x‖ ≤ B := by
  let Q : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i : Fin n, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
  have hQ_compact : IsCompact Q := isCompact_euclideanBox 0 1
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gLift x - euclideanMatrixCLM M x‖) :=
    (gLift.continuous.sub (euclideanMatrixCLM M).continuous).norm
  obtain ⟨B, hB⟩ := (hQ_compact.image hcont).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B 0, le_max_right B 0, fun x ↦ ?_⟩
  let k : Fin n → ℤ := fun i ↦ ⌊x.ofLp i⌋
  let r : EuclideanSpace ℝ (Fin n) := x - euclideanIntCastHom n k
  have hrQ : r ∈ Q := fun i ↦ by
    simp only [r, k, PiLp.sub_apply, euclideanIntCastHom_apply, Set.mem_Icc]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (x.ofLp i)]⟩
  have hxr : x = r + euclideanIntCastHom n k := (sub_add_cancel x _).symm
  have hper : gLift x - euclideanMatrixCLM M x = gLift r - euclideanMatrixCLM M r := by
    rw [hxr, heq r k, map_add, euclideanMatrixCLM_euclideanIntCastHom]
    abel
  rw [hper]
  have hmem : ‖gLift r - euclideanMatrixCLM M r‖ ∈ Metric.closedBall (0 : ℝ) B :=
    hB ⟨r, hrQ, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
  exact hmem.trans (le_max_left B 0)

/-- Every lattice-equivariant continuous map `gLift : E_n → E_n` is uniformly continuous. -/
theorem toralLift_uniformContinuous
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℤ)
    (heq : ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (M *ᵥ k)) :
    UniformContinuous gLift := by
  let Q : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i : Fin n, x.ofLp i ∈ Set.Icc (-1 : ℝ) 2}
  have hQ_compact : IsCompact Q := isCompact_euclideanBox (-1) 2
  have hucQ : UniformContinuousOn gLift Q := hQ_compact.uniformContinuousOn_of_continuous
    gLift.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hucQ
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hucQ ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun x y hxy ↦ ?_⟩
  let k : Fin n → ℤ := fun i ↦ ⌊x.ofLp i⌋
  let x' : EuclideanSpace ℝ (Fin n) := x - euclideanIntCastHom n k
  let y' : EuclideanSpace ℝ (Fin n) := y - euclideanIntCastHom n k
  have hx'Q : x' ∈ Q := fun i ↦ by
    simp only [x', k, PiLp.sub_apply, euclideanIntCastHom_apply, Set.mem_Icc]
    exact ⟨by linarith [Int.floor_le (x.ofLp i)], by linarith [Int.lt_floor_add_one (x.ofLp i)]⟩
  have hy'Q : y' ∈ Q := fun i ↦ by
    have hcoord : |x.ofLp i - y.ofLp i| < 1 := by
      have h1 : ‖(x - y).ofLp i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans_lt (hxy.trans_le (min_le_right δ 1))
    simp only [y', k, PiLp.sub_apply, euclideanIntCastHom_apply, Set.mem_Icc]
    have hfx := Int.floor_le (x.ofLp i)
    have hfx1 := Int.lt_floor_add_one (x.ofLp i)
    have hab := abs_lt.mp hcoord
    exact ⟨by linarith, by linarith⟩
  have hdist' : dist x' y' < δ := by
    rw [dist_eq_norm]
    have : x' - y' = x - y := by simp [x', y']
    rw [this, ← dist_eq_norm]
    exact hxy.trans_le (min_le_left δ 1)
  have hgx : gLift x = gLift x' + euclideanIntCastHom n (M *ᵥ k) := by
    have hx : x = x' + euclideanIntCastHom n k := (sub_add_cancel x _).symm
    rw [hx, heq]
  have hgy : gLift y = gLift y' + euclideanIntCastHom n (M *ᵥ k) := by
    have hy : y = y' + euclideanIntCastHom n k := (sub_add_cancel y _).symm
    rw [hy, heq]
  rw [hgx, hgy, dist_add_right]
  exact hδ x' hx'Q y' hy'Q hdist'

/-- Every continuous toral map `g : 𝕋^n → 𝕋^n` with lift `gLift` and matrix `M` is homotopic to
`toralEndo M`. -/
theorem toralMap_homotopic_toralEndo (g : C(EuclideanTorus n, EuclideanTorus n))
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℤ)
    (hlift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x))
    (heq : ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (M *ᵥ k)) :
    Nonempty (ContinuousMap.Homotopy g ⟨toralEndo M, continuous_toralEndo M⟩) := by
  let q : C(unitInterval × EuclideanSpace ℝ (Fin n), unitInterval × EuclideanTorus n) :=
    (ContinuousMap.id unitInterval).prodMap ⟨euclideanTorusMk n, continuous_euclideanTorusMk n⟩
  have hq : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  let G : C(unitInterval × EuclideanSpace ℝ (Fin n), EuclideanTorus n) :=
    ⟨fun p ↦ euclideanTorusMk n
        ((1 - (p.1 : ℝ)) • gLift p.2 + (p.1 : ℝ) • euclideanMatrixCLM M p.2), by
      refine (continuous_euclideanTorusMk n).comp ?_
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (gLift.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((euclideanMatrixCLM M).continuous.comp continuous_snd))⟩
  have hfac : Function.FactorsThrough G q := by
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hrel
    have ht : t₁ = t₂ := congrArg Prod.fst hrel
    subst ht
    have hx : x₁ - x₂ ∈ euclideanIntLattice n :=
      euclideanTorusMk_eq_iff.mp (congrArg Prod.snd hrel)
    obtain ⟨k, hk⟩ := hx
    have hx₁ : x₁ = x₂ + euclideanIntCastHom n k := eq_add_of_sub_eq' hk.symm
    change euclideanTorusMk n ((1 - (t₁ : ℝ)) • gLift x₁ + (t₁ : ℝ) • euclideanMatrixCLM M x₁) =
      euclideanTorusMk n ((1 - (t₁ : ℝ)) • gLift x₂ + (t₁ : ℝ) • euclideanMatrixCLM M x₂)
    rw [hx₁, heq x₂ k, (euclideanMatrixCLM M).map_add, euclideanMatrixCLM_euclideanIntCastHom]
    apply euclideanTorusMk_eq_iff.mpr
    have hdiff :
        ((1 - (t₁ : ℝ)) • (gLift x₂ + euclideanIntCastHom n (M *ᵥ k)) +
          (t₁ : ℝ) • (euclideanMatrixCLM M x₂ + euclideanIntCastHom n (M *ᵥ k))) -
        ((1 - (t₁ : ℝ)) • gLift x₂ + (t₁ : ℝ) • euclideanMatrixCLM M x₂) =
        euclideanIntCastHom n (M *ᵥ k) := by
      rw [smul_add, smul_add]
      have h1 : (1 - (t₁ : ℝ)) • euclideanIntCastHom n (M *ᵥ k) +
          (t₁ : ℝ) • euclideanIntCastHom n (M *ᵥ k) = euclideanIntCastHom n (M *ᵥ k) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      calc _ = ((1 - (t₁ : ℝ)) • euclideanIntCastHom n (M *ᵥ k) +
            (t₁ : ℝ) • euclideanIntCastHom n (M *ᵥ k)) := by abel
        _ = euclideanIntCastHom n (M *ᵥ k) := h1
    rw [hdiff]
    exact euclideanIntCastHom_mem_euclideanIntLattice n (M *ᵥ k)
  let Hmap : C(unitInterval × EuclideanTorus n, EuclideanTorus n) := hq.lift G hfac
  refine ⟨⟨Hmap, fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n p
    have h : Hmap ((0 : unitInterval), euclideanTorusMk n x) = G ((0 : unitInterval), x) :=
      DFunLike.congr_fun (hq.lift_comp G hfac) ((0 : unitInterval), x)
    simpa [G, hlift] using h
  · obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n p
    have h : Hmap ((1 : unitInterval), euclideanTorusMk n x) = G ((1 : unitInterval), x) :=
      DFunLike.congr_fun (hq.lift_comp G hfac) ((1 : unitInterval), x)
    simpa [G, toralEndo_mk] using h

private lemma eq_id_of_toralLift_id_at (h : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hlift : ∀ x, euclideanTorusMk n (h x) = euclideanTorusMk n x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ = x₀) : ∀ x, h x = x := by
  have hmem : ∀ x, h x - x ∈ euclideanIntLattice n := fun x ↦
    euclideanTorusMk_eq_iff.mp (hlift x)
  let φ : EuclideanSpace ℝ (Fin n) → euclideanIntLattice n := fun x ↦ ⟨h x - x, hmem x⟩
  have hloc : IsLocallyConstant φ :=
    (IsLocallyConstant.iff_continuous φ).mpr
      ((h.continuous.sub continuous_id).subtype_mk _)
  intro x
  have hEq := congrArg Subtype.val
    (hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀))
  simp only [φ, hx₀, sub_self] at hEq
  exact sub_eq_zero.mp hEq

/-- Every homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` lifts to a homeomorphism `fLift : E_n ≃ₜ E_n` equivariant
with respect to a unimodular integer matrix `A : Matrix (Fin n) (Fin n) ℤ` (`|A.det| = 1`). -/
theorem exists_toralHomeomorph_lift (f : EuclideanTorus n ≃ₜ EuclideanTorus n) :
    ∃ (fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (A : Matrix (Fin n) (Fin n) ℤ),
      |A.det| = 1 ∧
      (∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x)) ∧
      (∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k)) := by
  obtain ⟨y₀, hy₀⟩ := surjective_euclideanTorusMk n (f 0)
  obtain ⟨g₁, ⟨hg₁0, hg₁_lift⟩, -⟩ := existsUnique_toralMap_lift ⟨f, f.continuous⟩ y₀ hy₀
  have hlift₁ : ∀ x, euclideanTorusMk n (g₁ x) = f (euclideanTorusMk n x) :=
    fun x ↦ congrFun hg₁_lift x
  obtain ⟨A, hA_eq, -⟩ := existsUnique_toralLift_matrix ⟨f, f.continuous⟩ g₁ hlift₁
  obtain ⟨z₀, hz₀⟩ := surjective_euclideanTorusMk n (f.symm 0)
  obtain ⟨g₂₀, ⟨-, hg₂₀_lift⟩, -⟩ :=
    existsUnique_toralMap_lift ⟨f.symm, f.symm.continuous⟩ z₀ hz₀
  have hlift₂₀ : ∀ x, euclideanTorusMk n (g₂₀ x) = f.symm (euclideanTorusMk n x) :=
    fun x ↦ congrFun hg₂₀_lift x
  have hlat : g₂₀ y₀ ∈ euclideanIntLattice n := by
    have h0 : euclideanTorusMk n (g₂₀ y₀) = euclideanTorusMk n 0 := by
      rw [hlift₂₀, hy₀, f.symm_apply_apply]; rfl
    simpa using euclideanTorusMk_eq_iff.mp h0
  let g₂ : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x ↦ g₂₀ x - g₂₀ y₀, g₂₀.continuous.sub continuous_const⟩
  have hlift₂ : ∀ x, euclideanTorusMk n (g₂ x) = f.symm (euclideanTorusMk n x) := fun x ↦ by
    change euclideanTorusMk n (g₂₀ x - g₂₀ y₀) = f.symm (euclideanTorusMk n x)
    rw [map_sub, hlift₂₀, (euclideanTorusMk_eq_iff.mpr (by simpa using hlat) :
      euclideanTorusMk n (g₂₀ y₀) = euclideanTorusMk n 0), map_zero, sub_zero]
  obtain ⟨B, hB_eq, -⟩ := existsUnique_toralLift_matrix ⟨f.symm, f.symm.continuous⟩ g₂ hlift₂
  have hleft : ∀ x, g₂ (g₁ x) = x :=
    eq_id_of_toralLift_id_at (g₂.comp g₁) (fun x ↦ by
      simp [hlift₂, hlift₁]) (x₀ := 0) (by simp [g₂, hg₁0])
  have hright : ∀ x, g₁ (g₂ x) = x :=
    eq_id_of_toralLift_id_at (g₁.comp g₂) (fun x ↦ by
      simp [hlift₁, hlift₂]) (x₀ := y₀) (by simp [g₂, hg₁0])
  have hBA : B * A = 1 := by
    ext i j
    have h1 := hleft (0 + euclideanIntCastHom n (Pi.single j 1))
    rw [hA_eq, hB_eq, hleft 0, zero_add, zero_add] at h1
    have h2 := congrFun (injective_euclideanIntCastHom n h1) i
    simpa [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply,
      Matrix.mul_apply] using h2
  have hdet : |A.det| = 1 := by
    have hmul : B.det * A.det = 1 := by rw [← Matrix.det_mul, hBA, Matrix.det_one]
    have habs : |B.det| * |A.det| = 1 := by rw [← abs_mul, hmul, abs_one]
    have hA_nn : 0 ≤ |A.det| := abs_nonneg A.det
    have hB_nn : 0 ≤ |B.det| := abs_nonneg B.det
    have hA_ne : |A.det| ≠ 0 := by intro h0; rw [h0, mul_zero] at habs; omega
    have hB_pos : 1 ≤ |B.det| := by
      have : |B.det| ≠ 0 := by intro h0; rw [h0, zero_mul] at habs; omega
      omega
    have hA_pos : 1 ≤ |A.det| := by omega
    nlinarith
  let fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := g₁
      invFun := g₂
      left_inv := hleft
      right_inv := hright
      continuous_toFun := g₁.continuous
      continuous_invFun := g₂.continuous }
  exact ⟨fLift, A, hdet, hlift₁, hA_eq⟩

/-- Semiconjugacy of all integer powers of a homeomorphism lift `fLift` with `f`. -/
theorem toralLift_zpow_semiconj {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (m : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTorusMk n ((fLift ^ m) x) = (f ^ m) (euclideanTorusMk n x) := by
  have hpow : ∀ (g : EuclideanTorus n ≃ₜ EuclideanTorus n)
      (gLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
      (∀ z, euclideanTorusMk n (gLift z) = g (euclideanTorusMk n z)) →
      ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)),
        euclideanTorusMk n ((gLift ^ k) z) = (g ^ k) (euclideanTorusMk n z) := by
    intro g gLift hg k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hg, ih]
  cases m with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast] using hpow f fLift hlift k x
  | negSucc k =>
    have hsymm : ∀ z, euclideanTorusMk n (fLift.symm z) = f.symm (euclideanTorusMk n z) :=
      fun z ↦ by
        apply f.injective
        rw [← hlift, fLift.apply_symm_apply, f.apply_symm_apply]
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact hpow f.symm fLift.symm hsymm (k + 1) x

/-- Equivariance of the inverse lift `fLift.symm` with respect to `unimodularInvMatrix A`. -/
theorem toralLift_symm_equivariant {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    fLift.symm (x + euclideanIntCastHom n k) =
      fLift.symm x + euclideanIntCastHom n (unimodularInvMatrix A *ᵥ k) := by
  apply fLift.injective
  rw [fLift.apply_symm_apply, heq, fLift.apply_symm_apply, Matrix.mulVec_mulVec,
    mul_unimodularInvMatrix_of_abs_det_eq_one hA, Matrix.one_mulVec]

/-- Equivariance of natural powers `fLift ^ m` with respect to `A ^ m`. -/
theorem toralLift_pow_equivariant {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ}
    (heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    (fLift ^ m) (x + euclideanIntCastHom n k) =
      (fLift ^ m) x + euclideanIntCastHom n ((A ^ m) *ᵥ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, heq, Homeomorph.mul_apply, Matrix.mulVec_mulVec,
      pow_succ']

/-- Equivariance of all integer powers `fLift ^ m` with respect to `A ^ m` (for `m ≥ 0`) or
`(unimodularInvMatrix A) ^ (-m)` (for `m < 0`). -/
theorem toralLift_zpow_equivariant {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (m : ℤ) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ,
      ∀ x k, (fLift ^ m) (x + euclideanIntCastHom n k) =
        (fLift ^ m) x + euclideanIntCastHom n (M *ᵥ k) := by
  cases m with
  | ofNat k =>
    refine ⟨A ^ k, fun x v ↦ ?_⟩
    simpa [Int.ofNat_eq_natCast] using toralLift_pow_equivariant heq k x v
  | negSucc k =>
    refine ⟨(unimodularInvMatrix A) ^ (k + 1), fun x v ↦ ?_⟩
    have hsymm := toralLift_symm_equivariant hA heq
    have hpow := toralLift_pow_equivariant hsymm (k + 1) x v
    rw [zpow_negSucc, ← inv_pow]
    exact hpow

end UniversalCoverLifts

/-! ### 2. Lifted expansivity, shadowing, plaque contraction, and canonical bracket -/

section LiftedHyperbolicStructure

variable {n : ℕ}

private lemma dist_euclideanTorusMk_le (x y : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanTorusMk n x) (euclideanTorusMk n y) ≤ dist x y := by
  rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm

private lemma dist_euclideanTorusMk_eq_of_dist_le_half {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : dist x y ≤ 1 / 2) :
    dist (euclideanTorusMk n x) (euclideanTorusMk n y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm (QuotientAddGroup.le_norm_iff.mpr fun m hm ↦
    ?_)
  have hsub : m - (x - y) ∈ euclideanIntLattice n := euclideanTorusMk_eq_iff.mp hm
  rcases eq_or_ne (m - (x - y)) 0 with h0 | hne
  · rw [sub_eq_zero.mp h0]
  · rw [dist_eq_norm] at hxy
    linarith [one_le_norm_of_mem_euclideanIntLattice_ne_zero hsub hne, norm_sub_le m (x - y)]

/-- Lifting two-sided expansivity from `EuclideanTorus n` to `EuclideanSpace ℝ (Fin n)`. -/
theorem isTwoSidedExpansiveWith_toralLift {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    {c : ℝ} (hf : IsTwoSidedExpansiveWith c f) :
    IsTwoSidedExpansiveWith (min c (1 / 4)) fLift := by
  refine ⟨lt_min hf.1 (by norm_num), fun {x y} hxy ↦ ?_⟩
  have htor : ∀ k : ℤ, dist ((f ^ k) (euclideanTorusMk n x)) ((f ^ k) (euclideanTorusMk n y)) ≤ c :=
    fun k ↦ by
      rw [← toralLift_zpow_semiconj hlift k x, ← toralLift_zpow_semiconj hlift k y]
      exact (dist_euclideanTorusMk_le _ _).trans ((hxy k).trans (min_le_left c (1 / 4)))
  have hmk : euclideanTorusMk n x = euclideanTorusMk n y := hf.2 htor
  have h0 : dist x y ≤ 1 / 2 := by
    have := hxy 0
    simp only [zpow_zero, Homeomorph.one_apply] at this
    linarith [min_le_right c (1 / 4)]
  have hdist : dist x y = 0 := by
    rw [← dist_euclideanTorusMk_eq_of_dist_le_half h0, hmk, dist_self]
  exact dist_eq_zero.mp hdist

/-- Lifting two-sided shadowing from `EuclideanTorus n` to `EuclideanSpace ℝ (Fin n)`. -/
theorem hasTwoSidedShadowing_toralLift {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (hshad : HasTwoSidedShadowing f) :
    HasTwoSidedShadowing fLift := by
  have huc_f : UniformContinuous fLift :=
    toralLift_uniformContinuous ⟨fLift, fLift.continuous⟩ A heq
  have huc_s : UniformContinuous fLift.symm :=
    toralLift_uniformContinuous ⟨fLift.symm, fLift.symm.continuous⟩ (unimodularInvMatrix A)
      (toralLift_symm_equivariant hA heq)
  rw [Metric.uniformContinuous_iff] at huc_f huc_s
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := huc_f (1 / 8) (by norm_num)
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := huc_s (1 / 8) (by norm_num)
  intro ε hε
  let η : ℝ := min (min ε (1 / 8)) (min δ_f δ_s)
  have hη_pos : 0 < η := lt_min (lt_min hε (by norm_num)) (lt_min hδ_f_pos hδ_s_pos)
  have hη_le_ε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_eighth : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_δf : η ≤ δ_f := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_δs : η ≤ δ_s := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hshad η hη_pos
  let δ : ℝ := min (min δ₀ (1 / 8)) δ_s
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos (by norm_num)) hδ_s_pos
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hπξ : IsTwoSidedPseudoOrbit f δ₀ (fun m ↦ euclideanTorusMk n (ξ m)) :=
    ⟨hδ₀_pos, fun m ↦ by
      rw [← hlift (ξ m)]
      exact (dist_euclideanTorusMk_le _ _).trans_lt
        ((hξ.2 m).trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  obtain ⟨z, -, hz⟩ := hδ₀ (fun m ↦ euclideanTorusMk n (ξ m)) hπξ
  have hbij := bijOn_euclideanTorusMk_ball (ξ 0) (τ := η) (by linarith)
  have hz0 : z ∈ Metric.ball (euclideanTorusMk n (ξ 0)) η := by
    have := hz 0
    simpa only [zpow_zero, Homeomorph.one_apply, Metric.mem_ball] using this
  obtain ⟨zLift, hzLift_ball, hzLift_mk⟩ := hbij.2.2 hz0
  have hpos : ∀ k : ℕ, dist ((fLift ^ (k : ℤ)) zLift) (ξ (k : ℤ)) < η := by
    intro k
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, Metric.mem_ball] using hzLift_ball
    | succ k ih =>
      have hstep1 : dist (fLift ((fLift ^ (k : ℤ)) zLift)) (fLift (ξ (k : ℤ))) < 1 / 8 :=
        hδ_f (ih.trans_le hη_le_δf)
      have hstep2 : dist (fLift (ξ (k : ℤ))) (ξ ((k : ℤ) + 1)) < 1 / 8 :=
        (hξ.2 (k : ℤ)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have htri : dist ((fLift ^ ((k + 1 : ℕ) : ℤ)) zLift) (ξ ((k + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
        have heq1 : (fLift ^ ((k + 1 : ℕ) : ℤ)) zLift = fLift ((fLift ^ (k : ℤ)) zLift) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
        rw [heq1, Nat.cast_add, Nat.cast_one]
        linarith [dist_triangle (fLift ((fLift ^ (k : ℤ)) zLift))
          (fLift (ξ (k : ℤ))) (ξ ((k : ℤ) + 1))]
      rw [← dist_euclideanTorusMk_eq_of_dist_le_half htri, toralLift_zpow_semiconj hlift, hzLift_mk]
      exact hz ((k + 1 : ℕ) : ℤ)
  have hneg : ∀ k : ℕ, dist ((fLift ^ (-(k : ℤ))) zLift) (ξ (-(k : ℤ))) < η := by
    intro k
    induction k with
    | zero => simpa only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply, Metric.mem_ball]
        using hzLift_ball
    | succ k ih =>
      have hstep1 : dist (fLift.symm ((fLift ^ (-(k : ℤ))) zLift))
          (fLift.symm (ξ (-(k : ℤ)))) < 1 / 8 :=
        hδ_s (ih.trans_le hη_le_δs)
      have hstep2 : dist (fLift.symm (ξ (-(k : ℤ)))) (ξ (-((k + 1 : ℕ) : ℤ))) < 1 / 8 := by
        have h1 : dist (ξ (-(k : ℤ))) (fLift (ξ (-((k + 1 : ℕ) : ℤ)))) < δ_s := by
          rw [dist_comm]
          have hidx : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
          simpa only [hidx] using (hξ.2 (-((k + 1 : ℕ) : ℤ))).trans_le (min_le_right _ _)
        simpa only [fLift.symm_apply_apply] using hδ_s h1
      have htri : dist ((fLift ^ (-((k + 1 : ℕ) : ℤ))) zLift) (ξ (-((k + 1 : ℕ) : ℤ))) ≤ 1 / 2 := by
        have heq1 : (fLift ^ (-((k + 1 : ℕ) : ℤ))) zLift =
            fLift.symm ((fLift ^ (-(k : ℤ))) zLift) := by
          rw [show -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) by omega,
            homeomorph_zpow_add_apply, _root_.zpow_neg_one]
          rfl
        rw [heq1]
        linarith [dist_triangle (fLift.symm ((fLift ^ (-(k : ℤ))) zLift))
          (fLift.symm (ξ (-(k : ℤ)))) (ξ (-((k + 1 : ℕ) : ℤ)))]
      rw [← dist_euclideanTorusMk_eq_of_dist_le_half htri, toralLift_zpow_semiconj hlift, hzLift_mk]
      exact hz (-((k + 1 : ℕ) : ℤ))
  refine ⟨zLift, hε, fun m ↦ ?_⟩
  cases m with
  | ofNat k => exact (hpos k).trans_le hη_le_ε
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl]
    exact (hneg (k + 1)).trans_le hη_le_ε

/-- Finite-window separation modulus lifted to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_dist_lt_of_forall_abs_le_toralLift {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    {c ε η : ℝ} (hf : IsTwoSidedExpansiveWith c f) (hε : ε ≤ min c (1 / 4)) (hη : 0 < η) :
    ∃ N : ℕ, ∀ x y : EuclideanSpace ℝ (Fin n),
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((fLift ^ k) x) ((fLift ^ k) y) ≤ ε) → dist x y < η := by
  obtain ⟨N, hN⟩ := hf.exists_dist_lt_of_forall_abs_le (hε.trans (min_le_left c (1 / 4))) hη
  refine ⟨N, fun x y hwin ↦ ?_⟩
  have htor : dist (euclideanTorusMk n x) (euclideanTorusMk n y) < η :=
    hN (euclideanTorusMk n x) (euclideanTorusMk n y) fun k hk ↦ by
      rw [← toralLift_zpow_semiconj hlift k x, ← toralLift_zpow_semiconj hlift k y]
      exact (dist_euclideanTorusMk_le _ _).trans (hwin k hk)
  have h0 : dist x y ≤ 1 / 2 := by
    have := hwin 0 (by simp)
    simp only [zpow_zero, Homeomorph.one_apply] at this
    linarith [hε.trans (min_le_right c (1 / 4))]
  rwa [← dist_euclideanTorusMk_eq_of_dist_le_half h0]

/-- Uniform forward and backward plaque contraction lifted to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_uniform_plaque_contraction_toralLift {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    {c ε η : ℝ} (hf : IsTwoSidedExpansiveWith c f) (hε : ε ≤ min c (1 / 4)) (hη : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ w ∈ localStableSet fLift ε x, dist ((fLift ^ (m : ℤ)) w) ((fLift ^ (m : ℤ)) x) < η) ∧
        (∀ w ∈ localUnstableSet fLift ε x,
          dist ((fLift ^ (-(m : ℤ))) w) ((fLift ^ (-(m : ℤ))) x) < η) := by
  obtain ⟨N, hN⟩ := hf.exists_uniform_plaque_contraction (hε.trans (min_le_left c (1 / 4))) hη
  refine ⟨N, fun m hm x ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hws : euclideanTorusMk n w ∈ localStableSet f ε (euclideanTorusMk n x) := fun k ↦ by
      rw [← toralLift_zpow_semiconj hlift, ← toralLift_zpow_semiconj hlift]
      exact (dist_euclideanTorusMk_le _ _).trans (hw k)
    have hlt := (hN m hm (euclideanTorusMk n x)).1 (euclideanTorusMk n w) hws
    rw [← toralLift_zpow_semiconj hlift, ← toralLift_zpow_semiconj hlift] at hlt
    have hle : dist ((fLift ^ (m : ℤ)) w) ((fLift ^ (m : ℤ)) x) ≤ 1 / 2 := by
      rw [dist_comm]
      linarith [hw m, hε.trans (min_le_right c (1 / 4))]
    rwa [← dist_euclideanTorusMk_eq_of_dist_le_half hle]
  · have hwu : euclideanTorusMk n w ∈ localUnstableSet f ε (euclideanTorusMk n x) := fun k ↦ by
      rw [← toralLift_zpow_semiconj hlift, ← toralLift_zpow_semiconj hlift]
      exact (dist_euclideanTorusMk_le _ _).trans (hw k)
    have hlt := (hN m hm (euclideanTorusMk n x)).2 (euclideanTorusMk n w) hwu
    rw [← toralLift_zpow_semiconj hlift, ← toralLift_zpow_semiconj hlift] at hlt
    have hle : dist ((fLift ^ (-(m : ℤ))) w) ((fLift ^ (-(m : ℤ))) x) ≤ 1 / 2 := by
      rw [dist_comm]
      linarith [hw m, hε.trans (min_le_right c (1 / 4))]
    rwa [← dist_euclideanTorusMk_eq_of_dist_le_half hle]

/-- Existence of a canonical lifted bracket `br : E_n → E_n → E_n` for any lift `fLift` of a
topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n`, satisfying plaque membership, uniqueness,
idempotence, lattice equivariance, local `fLift`- and `fLift.symm`-equivariance, and uniform
continuity. -/
theorem exists_toralBracket {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (hTA : IsTopologicalAnosov f) :
    ∃ (c₀ ε₀ δ₀ δ₁ : ℝ)
      (br : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ δ₀ ≤ ε₀ ∧ 4 * ε₀ ≤ c₀ ∧ c₀ ≤ 1 / 4 ∧
      IsTwoSidedExpansiveWith c₀ fLift ∧
      (∀ a b, dist a b < δ₀ →
        br a b ∈ localStableSet fLift ε₀ a ∧ br a b ∈ localUnstableSet fLift ε₀ b) ∧
      (∀ a b z, dist a b < δ₀ →
        z ∈ localStableSet fLift (c₀ / 2) a → z ∈ localUnstableSet fLift (c₀ / 2) b → z = br a b) ∧
      (∀ a, br a a = a) ∧
      (∀ a b k, dist a b < δ₀ →
        br (a + euclideanIntCastHom n k) (b + euclideanIntCastHom n k) =
          br a b + euclideanIntCastHom n k) ∧
      (∀ a b, dist a b < δ₁ →
        dist (fLift a) (fLift b) < δ₀ ∧ fLift (br a b) = br (fLift a) (fLift b) ∧
        dist (fLift.symm a) (fLift.symm b) < δ₀ ∧
          fLift.symm (br a b) = br (fLift.symm a) (fLift.symm b)) ∧
      (∀ η > 0, ∃ δ' > 0, ∀ a a' b b',
        dist a b < δ₀ → dist a' b' < δ₀ → dist a a' < δ' → dist b b' < δ' →
          dist (br a b) (br a' b') < η) := by
  classical
  obtain ⟨⟨c, hc_exp⟩, hshad⟩ := hTA
  let c₀ : ℝ := min c (1 / 4)
  have hc₀_pos : 0 < c₀ := lt_min hc_exp.1 (by norm_num)
  have hc₀_le_quarter : c₀ ≤ 1 / 4 := min_le_right c (1 / 4)
  have hfLift_exp : IsTwoSidedExpansiveWith c₀ fLift :=
    isTwoSidedExpansiveWith_toralLift hlift hc_exp
  have hfLift_shad : HasTwoSidedShadowing fLift := hasTwoSidedShadowing_toralLift hA hlift heq hshad
  let ε₀ : ℝ := c₀ / 4
  have hε₀_def : ε₀ = c₀ / 4 := rfl
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨δ₀', hδ₀'_pos, hδ₀'⟩ := hfLift_shad (ε₀ / 2) (half_pos hε₀_pos)
  let δ₀ : ℝ := min δ₀' (ε₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀'_pos (half_pos hε₀_pos)
  have hex : ∀ a b : EuclideanSpace ℝ (Fin n), dist a b < δ₀ →
      ∃ z : EuclideanSpace ℝ (Fin n),
        z ∈ localStableSet fLift ε₀ a ∧ z ∈ localUnstableSet fLift ε₀ b := fun a b hab ↦ by
    let ξ : ℤ → EuclideanSpace ℝ (Fin n) := fun m ↦ if 0 ≤ m then (fLift ^ m) a else (fLift ^ m) b
    have hξ : IsTwoSidedPseudoOrbit fLift δ₀' ξ := by
      refine ⟨hδ₀'_pos, fun m ↦ ?_⟩
      by_cases hm0 : 0 ≤ m
      · have hm1 : 0 ≤ m + 1 := by omega
        simp only [ξ, hm0, hm1, ↓reduceIte]
        have hstep : fLift ((fLift ^ m) a) = (fLift ^ (m + 1)) a := by
          rw [add_comm, homeomorph_zpow_add_apply, zpow_one]
        rw [hstep, dist_self]; exact hδ₀'_pos
      · by_cases hm1 : 0 ≤ m + 1
        · have hm_eq : m = -1 := by omega
          subst hm_eq
          simp only [ξ, show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte,
            neg_add_cancel, zpow_zero, Homeomorph.one_apply, _root_.zpow_neg_one]
          change dist (fLift (fLift.symm b)) a < δ₀'
          rw [fLift.apply_symm_apply, dist_comm]
          exact hab.trans_le (min_le_left _ _)
        · simp only [ξ, hm0, hm1, ↓reduceIte]
          have hstep : fLift ((fLift ^ m) b) = (fLift ^ (m + 1)) b := by
            rw [add_comm, homeomorph_zpow_add_apply, zpow_one]
          rw [hstep, dist_self]; exact hδ₀'_pos
    obtain ⟨z, -, hz⟩ := hδ₀' ξ hξ
    refine ⟨z, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hz (k : ℤ)
      simp only [ξ, Nat.cast_nonneg, ↓reduceIte] at hk
      rw [dist_comm]; linarith
    · cases k with
      | zero =>
        have h0 := hz 0
        simp only [ξ, le_refl, ↓reduceIte, zpow_zero, Homeomorph.one_apply] at h0
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
        have hab' : dist a b < ε₀ / 2 := hab.trans_le (min_le_right _ _)
        linarith [dist_triangle b a z, dist_comm a b, dist_comm z a]
      | succ k =>
        have hk := hz (-((k + 1 : ℕ) : ℤ))
        simp only [ξ, show ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte] at hk
        rw [dist_comm]; linarith
  let br : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun a b ↦ if h : dist a b < δ₀ then (hex a b h).choose else a
  have hmem : ∀ a b, dist a b < δ₀ →
      br a b ∈ localStableSet fLift ε₀ a ∧ br a b ∈ localUnstableSet fLift ε₀ b := fun a b hab ↦ by
    simpa only [br, hab, ↓reduceDIte] using (hex a b hab).choose_spec
  have huniq : ∀ a b z, dist a b < δ₀ →
      z ∈ localStableSet fLift (c₀ / 2) a → z ∈ localUnstableSet fLift (c₀ / 2) b → z = br a b :=
    fun a b z hab hzs hzu ↦ by
      have hbr := hmem a b hab
      exact hfLift_exp.eq_of_mem_localStableSet_inter_localUnstableSet (by linarith)
        ⟨hzs, hzu⟩
        ⟨localStableSet_mono (by linarith [hε₀_def]) a hbr.1,
          localUnstableSet_mono (by linarith [hε₀_def]) b hbr.2⟩
  have hdiag : ∀ a, br a a = a := fun a ↦
    (huniq a a a (by rw [dist_self]; exact hδ₀_pos)
      (mem_localStableSet_self (by positivity) a)
      (mem_localUnstableSet_self (by positivity) a)).symm
  have hlat : ∀ a b k, dist a b < δ₀ →
      br (a + euclideanIntCastHom n k) (b + euclideanIntCastHom n k) =
        br a b + euclideanIntCastHom n k := fun a b k hab ↦ by
    have hab' : dist (a + euclideanIntCastHom n k) (b + euclideanIntCastHom n k) < δ₀ := by
      rwa [dist_add_right]
    have hbr := hmem a b hab
    refine (huniq _ _ (br a b + euclideanIntCastHom n k) hab' (fun m ↦ ?_) (fun m ↦ ?_)).symm
    · obtain ⟨M, hM⟩ := toralLift_zpow_equivariant hA heq (m : ℤ)
      rw [hM, hM, dist_add_right]
      exact (hbr.1 m).trans (by linarith [hε₀_def])
    · obtain ⟨M, hM⟩ := toralLift_zpow_equivariant hA heq (-(m : ℤ))
      rw [hM, hM, dist_add_right]
      exact (hbr.2 m).trans (by linarith [hε₀_def])
  have huc : ∀ η > 0, ∃ δ' > 0, ∀ a a' b b',
      dist a b < δ₀ → dist a' b' < δ₀ → dist a a' < δ' → dist b b' < δ' →
        dist (br a b) (br a' b') < η := fun η hη ↦ by
    obtain ⟨N, hN⟩ := exists_dist_lt_of_forall_abs_le_toralLift hlift hc_exp le_rfl hη
    have huc_zpow : ∀ k : ℤ, UniformContinuous (fLift ^ k) := fun k ↦ by
      obtain ⟨M, hM⟩ := toralLift_zpow_equivariant hA heq k
      exact toralLift_uniformContinuous ⟨fLift ^ k, (fLift ^ k).continuous⟩ M hM
    have hδ_each : ∀ k : ℤ, ∃ δk > 0, ∀ u v, dist u v < δk →
        dist ((fLift ^ k) u) ((fLift ^ k) v) < c₀ / 2 := fun k ↦
      Metric.uniformContinuous_iff.mp (huc_zpow k) (c₀ / 2) (half_pos hc₀_pos)
    choose δk hδk_pos hδk using hδ_each
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let δ' : ℝ := S.inf' hS_ne δk
    have hδ'_pos : 0 < δ' := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ hδk_pos k
    refine ⟨δ', hδ'_pos, fun a a' b b' hab hab' haa' hbb' ↦ hN (br a b) (br a' b') fun k hk ↦ ?_⟩
    have hkS : k ∈ S := Finset.mem_Icc.mpr (abs_le.mp hk)
    have hδ'_le : δ' ≤ δk k := Finset.inf'_le δk hkS
    have hbr := hmem a b hab
    have hbr' := hmem a' b' hab'
    by_cases hk0 : 0 ≤ k
    · lift k to ℕ using hk0
      have h1 : dist ((fLift ^ (k : ℤ)) a) ((fLift ^ (k : ℤ)) (br a b)) ≤ ε₀ := hbr.1 k
      have h2 : dist ((fLift ^ (k : ℤ)) a) ((fLift ^ (k : ℤ)) a') < c₀ / 2 :=
        hδk (k : ℤ) a a' (haa'.trans_le hδ'_le)
      have h3 : dist ((fLift ^ (k : ℤ)) a') ((fLift ^ (k : ℤ)) (br a' b')) ≤ ε₀ := hbr'.1 k
      have htri := dist_triangle4 ((fLift ^ (k : ℤ)) (br a b)) ((fLift ^ (k : ℤ)) a)
        ((fLift ^ (k : ℤ)) a') ((fLift ^ (k : ℤ)) (br a' b'))
      rw [dist_comm ((fLift ^ (k : ℤ)) (br a b)) ((fLift ^ (k : ℤ)) a)] at htri
      linarith [hε₀_def]
    · have hkn : 0 ≤ -k := by omega
      lift -k to ℕ using hkn with m hm
      have hk_eq : k = -(m : ℤ) := by omega
      subst hk_eq
      have h1 : dist ((fLift ^ (-(m : ℤ))) b) ((fLift ^ (-(m : ℤ))) (br a b)) ≤ ε₀ := hbr.2 m
      have h2 : dist ((fLift ^ (-(m : ℤ))) b) ((fLift ^ (-(m : ℤ))) b') < c₀ / 2 :=
        hδk (-(m : ℤ)) b b' (hbb'.trans_le hδ'_le)
      have h3 : dist ((fLift ^ (-(m : ℤ))) b') ((fLift ^ (-(m : ℤ))) (br a' b')) ≤ ε₀ := hbr'.2 m
      have htri := dist_triangle4 ((fLift ^ (-(m : ℤ))) (br a b)) ((fLift ^ (-(m : ℤ))) b)
        ((fLift ^ (-(m : ℤ))) b') ((fLift ^ (-(m : ℤ))) (br a' b'))
      rw [dist_comm ((fLift ^ (-(m : ℤ))) (br a b)) ((fLift ^ (-(m : ℤ))) b)] at htri
      linarith [hε₀_def]
  have huc_f := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨fLift, fLift.continuous⟩ A heq)
  have huc_s := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨fLift.symm, fLift.symm.continuous⟩ (unimodularInvMatrix A)
      (toralLift_symm_equivariant hA heq))
  obtain ⟨δ_f1, hδ_f1_pos, hδ_f1⟩ := huc_f δ₀ hδ₀_pos
  obtain ⟨δ_s1, hδ_s1_pos, hδ_s1⟩ := huc_s δ₀ hδ₀_pos
  obtain ⟨δ_f2, hδ_f2_pos, hδ_f2⟩ := huc_f (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨δ_s2, hδ_s2_pos, hδ_s2⟩ := huc_s (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨δ_br, hδ_br_pos, hδ_br⟩ := huc (min δ_f2 δ_s2) (lt_min hδ_f2_pos hδ_s2_pos)
  let δ₁ : ℝ := min (min δ₀ δ_br) (min δ_f1 δ_s1)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ₀_pos hδ_br_pos) (lt_min hδ_f1_pos hδ_s1_pos)
  refine ⟨c₀, ε₀, δ₀, δ₁, br, hδ₁_pos, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (by linarith [hε₀_pos]), by linarith [hε₀_def], hc₀_le_quarter,
    hfLift_exp, hmem, huniq, hdiag, hlat, fun a b hab ↦ ?_, huc⟩
  have hab₀ : dist a b < δ₀ := hab.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hab_br : dist a b < δ_br := hab.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hfab₀ : dist (fLift a) (fLift b) < δ₀ :=
    hδ_f1 (hab.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsab₀ : dist (fLift.symm a) (fLift.symm b) < δ₀ :=
    hδ_s1 (hab.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hbr_b : dist (br a b) b < δ_f2 := by
    have h1 := hδ_br a b b b hab₀ (by rw [dist_self]; exact hδ₀_pos) hab_br
      (by rw [dist_self]; exact hδ_br_pos)
    rw [hdiag b] at h1
    exact h1.trans_le (min_le_left _ _)
  have hbr_a : dist (br a b) a < δ_s2 := by
    have h1 := hδ_br a a b a hab₀ (by rw [dist_self]; exact hδ₀_pos)
      (by rw [dist_self]; exact hδ_br_pos) (by rwa [dist_comm])
    rw [hdiag a] at h1
    exact h1.trans_le (min_le_right _ _)
  have hbr := hmem a b hab₀
  refine ⟨hfab₀, ?_, hsab₀, ?_⟩
  · refine huniq (fLift a) (fLift b) (fLift (br a b)) hfab₀ (fun m ↦ ?_) (fun m ↦ ?_)
    · have hstep : ∀ z, (fLift ^ (m : ℤ)) (fLift z) = (fLift ^ ((m + 1 : ℕ) : ℤ)) z := fun z ↦ by
        rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
      rw [hstep, hstep]
      exact (hbr.1 (m + 1)).trans (by linarith [hε₀_def])
    · cases m with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
        rw [dist_comm]
        exact (hδ_f2 hbr_b).le
      | succ m =>
        have hstep : ∀ z, (fLift ^ (-((m + 1 : ℕ) : ℤ))) (fLift z) =
            (fLift ^ (-(m : ℤ))) z := fun z ↦ by
          have h := homeomorph_zpow_add_apply fLift (-((m + 1 : ℕ) : ℤ)) 1 z
          simpa only [zpow_one, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] using h.symm
        rw [hstep, hstep]
        exact (hbr.2 m).trans (by linarith [hε₀_def])
  · refine huniq (fLift.symm a) (fLift.symm b) (fLift.symm (br a b)) hsab₀ (fun m ↦ ?_) (fun m ↦ ?_)
    · cases m with
      | zero =>
        simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
        rw [dist_comm]
        exact (hδ_s2 hbr_a).le
      | succ m =>
        have hstep : ∀ z, (fLift ^ ((m + 1 : ℕ) : ℤ)) (fLift.symm z) =
            (fLift ^ (m : ℤ)) z := fun z ↦ by
          have h := homeomorph_zpow_add_apply fLift ((m + 1 : ℕ) : ℤ) (-1) z
          rw [_root_.zpow_neg_one, show ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) by omega] at h
          exact h.symm
        rw [hstep, hstep]
        exact (hbr.1 m).trans (by linarith [hε₀_def])
    · have hstep : ∀ z, (fLift ^ (-(m : ℤ))) (fLift.symm z) =
          (fLift ^ (-((m + 1 : ℕ) : ℤ))) z := fun z ↦ by
        have h := homeomorph_zpow_add_apply fLift (-(m : ℤ)) (-1) z
        rw [_root_.zpow_neg_one, show -(m : ℤ) + -1 = -((m + 1 : ℕ) : ℤ) by omega] at h
        exact h.symm
      rw [hstep, hstep]
      exact (hbr.2 (m + 1)).trans (by linarith [hε₀_def])

end LiftedHyperbolicStructure

/-! ### 3. Index-1-or-2 sublattice covers -/

section SublatticeCovers

variable {n : ℕ}

/-- Given any additive character `σ : (Fin n → ℤ) →+ ZMod 2` invariant under `A` (`|A.det| = 1`),
there exist integer matrices `P` and `B` with `P.det ∈ {1, 2}`, `ker σ = range (P *ᵥ ·)`,
`A * P = P * B`, and `|B.det| = 1`. -/
theorem exists_index_le_two_sublattice_matrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (σ : (Fin n → ℤ) →+ ZMod 2) (hσA : ∀ k, σ (A *ᵥ k) = σ k) :
    ∃ (P B : Matrix (Fin n) (Fin n) ℤ),
      (P.det = 1 ∨ P.det = 2) ∧
      (∀ v : Fin n → ℤ, σ v = 0 ↔ ∃ k, P *ᵥ k = v) ∧
      A * P = P * B ∧ |B.det| = 1 := by
  classical
  by_cases htriv : ∀ j : Fin n, σ (Pi.single j 1) = 0
  · refine ⟨1, A, Or.inl Matrix.det_one, fun v ↦ ?_, by simp, hA⟩
    have hσv : σ v = 0 := by
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℤ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_zsmul, htriv j, smul_zero]
    exact ⟨fun _ ↦ ⟨v, Matrix.one_mulVec v⟩, fun _ ↦ hσv⟩
  · push Not at htriv
    obtain ⟨j₀, hj₀⟩ := htriv
    have hne0_eq1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hj₀_one : σ (Pi.single j₀ 1) = 1 := hne0_eq1 _ hj₀
    let P : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j ↦
        if i = j₀ then (if j = j₀ then 2 else if σ (Pi.single j 1) = 0 then 0 else 1)
        else (if i = j then 1 else 0)
    have hP_det : P.det = 2 := by
      rw [Matrix.det_apply]
      have hzero : ∀ τ : Equiv.Perm (Fin n), τ ≠ 1 →
          Equiv.Perm.sign τ • ∏ i : Fin n, P (τ i) i = 0 := fun τ hτ ↦ by
        have hex_i : ∃ i : Fin n, τ i ≠ i ∧ τ i ≠ j₀ := by
          by_contra hnone
          push Not at hnone
          have h1 : ∀ i : Fin n, τ i ≠ i → τ i = j₀ := hnone
          obtain ⟨a, ha⟩ : ∃ a, τ a ≠ a := by
            by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
          have hτa : τ a = j₀ := h1 a ha
          have hj₀_ne : τ j₀ ≠ j₀ := by
            intro hfix
            have ha_eq : a = j₀ := τ.injective (hτa.trans hfix.symm)
            rw [ha_eq] at ha
            exact ha hfix
          exact hj₀_ne (h1 j₀ hj₀_ne)
        obtain ⟨i, hτi_ne, hτi_j₀⟩ := hex_i
        have hPi : P (τ i) i = 0 := by simp [P, hτi_j₀, hτi_ne]
        have hprod : ∏ j : Fin n, P (τ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hPi
        rw [hprod, smul_zero]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) (fun τ _ hτ ↦ hzero τ hτ)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [Finset.prod_eq_single j₀ (fun i _ hi ↦ by simp [P, hi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [P]
    have hP_col : ∀ j : Fin n, σ (P *ᵥ Pi.single j 1) = 0 := fun j ↦ by
      by_cases hj : j = j₀
      · rw [hj]
        have hvec : P *ᵥ Pi.single j₀ 1 = (2 : ℤ) • Pi.single j₀ 1 := by
          ext i
          by_cases hi : i = j₀
          · rw [hi]; simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
          · simp [P, hi, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hvec, map_zsmul, hj₀_one]
        decide
      · by_cases hσj : σ (Pi.single j 1) = 0
        · have hvec : P *ᵥ Pi.single j 1 = Pi.single j 1 := by
            ext i
            by_cases hi : i = j₀
            · rw [hi]; simp [P, hj, hσj, Matrix.mulVec, dotProduct, Pi.single_apply]
            · simp [P, hi, Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hvec, hσj]
        · have hσj1 : σ (Pi.single j 1) = 1 := hne0_eq1 _ hσj
          have hvec : P *ᵥ Pi.single j 1 = Pi.single j 1 + Pi.single j₀ 1 := by
            ext i
            by_cases hi : i = j₀
            · rw [hi]; simp [P, hj, hσj, Matrix.mulVec, dotProduct, Pi.single_apply]
            · simp [P, hi, Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hvec, map_add, hσj1, hj₀_one]
          decide
    have hker : ∀ v : Fin n → ℤ, σ v = 0 ↔ ∃ k, P *ᵥ k = v := fun v ↦ by
      constructor
      · intro hv
        let c : Fin n → ℤ := fun j ↦ if σ (Pi.single j 1) = 0 then 0 else 1
        let S : ℤ := ∑ j ∈ Finset.univ.erase j₀, c j * v j
        have hS_mod : ((v j₀ - S : ℤ) : ZMod 2) = 0 := by
          have hv_exp : v = ∑ j : Fin n, v j • Pi.single j (1 : ℤ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply]
          have hσv : σ v = ∑ j : Fin n, (v j : ZMod 2) * σ (Pi.single j 1) := by
            conv_lhs => rw [hv_exp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_zsmul, zsmul_eq_mul]
          rw [hv] at hσv
          have hsplit : ∑ j : Fin n, (v j : ZMod 2) * σ (Pi.single j 1) =
              (v j₀ : ZMod 2) * σ (Pi.single j₀ 1) +
                ∑ j ∈ Finset.univ.erase j₀, (v j : ZMod 2) * σ (Pi.single j 1) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
          rw [hsplit, hj₀_one, mul_one] at hσv
          have hsum_eq : (S : ZMod 2) =
              ∑ j ∈ Finset.univ.erase j₀, (v j : ZMod 2) * σ (Pi.single j 1) := by
            simp only [S, Int.cast_sum, Int.cast_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hσj : σ (Pi.single j 1) = 0
            · simp [c, hσj]
            · have hσj1 : σ (Pi.single j 1) = 1 := hne0_eq1 _ hσj
              simp [c, hσj1]
          have hchar : ((v j₀ - S : ℤ) : ZMod 2) = (v j₀ : ZMod 2) + (S : ZMod 2) := by
            push_cast
            have : -(S : ZMod 2) = (S : ZMod 2) := CharTwo.neg_eq _
            rw [sub_eq_add_neg, this]
          rw [hchar, hsum_eq, ← hσv]
        have hdvd : (2 : ℤ) ∣ (v j₀ - S) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (v j₀ - S) 2).mp hS_mod
        obtain ⟨q, hq⟩ := hdvd
        let k : Fin n → ℤ := fun j ↦ if j = j₀ then q else v j
        refine ⟨k, ?_⟩
        ext i
        by_cases hi : i = j₀
        · rw [hi]
          simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, ↓reduceIte]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hfirst : (if j₀ = j₀ then (2 : ℤ) else if σ (Pi.single j₀ 1) = 0 then 0 else 1) *
              k j₀ = 2 * q := by simp [k]
          have hrest : ∑ j ∈ Finset.univ.erase j₀,
              (if j = j₀ then (2 : ℤ) else if σ (Pi.single j 1) = 0 then 0 else 1) * k j = S := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
            simp [hne, k, c]
          rw [hfirst, hrest]
          linarith
        · simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, hi, ↓reduceIte]
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [k, hi]
      · rintro ⟨k, rfl⟩
        have hk : k = ∑ j : Fin n, k j • Pi.single j (1 : ℤ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        rw [hk, Matrix.mulVec_sum, map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [Matrix.mulVec_smul, map_zsmul, hP_col j, smul_zero]
    have hcolB : ∀ j : Fin n, ∃ col : Fin n → ℤ, P *ᵥ col = A *ᵥ (P *ᵥ Pi.single j 1) := fun j ↦
      (hker _).mp ((hσA _).trans (hP_col j))
    choose colB hcolB using hcolB
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ colB j i
    have hAP_PB : A * P = P * B := by
      ext i j
      have h1 : (P *ᵥ colB j) i = (A *ᵥ (P *ᵥ Pi.single j 1)) i := congrFun (hcolB j) i
      have hLHS : (A * P) i j = (A *ᵥ (P *ᵥ Pi.single j 1)) i := by
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hRHS : (P * B) i j = (P *ᵥ colB j) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, B]
      rw [hLHS, hRHS, h1]
    have hB_det : |B.det| = 1 := by
      have h1 : A.det * P.det = P.det * B.det := by
        rw [← Matrix.det_mul, hAP_PB, Matrix.det_mul]
      rw [hP_det] at h1
      have h2 : B.det = A.det := by linarith
      rw [h2, hA]
    exact ⟨P, B, Or.inr hP_det, hker, hAP_PB, hB_det⟩

private noncomputable def euclideanIntMatrixCLE_of_det_ne_zero {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : P.det ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
  let Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (Int.castRingHom ℝ)
  have hdet_eq : Pℝ.det = (P.det : ℝ) := by
    simpa [Pℝ] using (RingHom.map_det (Int.castRingHom ℝ) P).symm
  have hdet : Pℝ.det ≠ 0 := by rw [hdet_eq]; exact Int.cast_ne_zero.mpr hP
  have hsm : ∀ v : EuclideanSpace ℝ (Fin n),
      euclideanMatrixCLM (P.det • (1 : Matrix (Fin n) (Fin n) ℤ)) v = Pℝ.det • v := fun v ↦ by
    ext i
    rw [Matrix.smul_one_eq_diagonal]
    simp [euclideanMatrixCLM_apply, hdet_eq]
  let invCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Pℝ.det)⁻¹ • euclideanMatrixCLM P.adjugate
  refine ContinuousLinearEquiv.equivOfInverse (euclideanMatrixCLM P) invCLM
    (fun v ↦ ?_) (fun v ↦ ?_)
  · simp only [invCLM, smul_apply]
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, Matrix.adjugate_mul,
      hsm, inv_smul_smul₀ hdet]
  · simp only [invCLM, smul_apply, map_smul]
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, Matrix.mul_adjugate,
      hsm, inv_smul_smul₀ hdet]

/-- Descending a two-sided expansive, two-sided shadowing lattice-equivariant homeomorphism
`gLift : E_n ≃ₜ E_n` to a topological Anosov homeomorphism `g : 𝕋^n ≃ₜ 𝕋^n`. -/
private theorem isTopologicalAnosov_of_toralLift {g : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {gLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : |B.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x))
    (heq : ∀ x k, gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (B *ᵥ k))
    (hexp : IsTwoSidedExpansive gLift) (hshad : HasTwoSidedShadowing gLift) :
    IsTopologicalAnosov g := by
  obtain ⟨c, hc⟩ := hexp
  have huc_f := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨gLift, gLift.continuous⟩ B heq)
  have huc_s := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨gLift.symm, gLift.symm.continuous⟩ (unimodularInvMatrix B)
      (toralLift_symm_equivariant hB heq))
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := huc_f (1 / 4) (by norm_num)
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := huc_s (1 / 4) (by norm_num)
  let c₀ : ℝ := min (min (c / 2) (1 / 8)) (min (δ_f / 2) (δ_s / 2))
  have hc₀_pos : 0 < c₀ :=
    lt_min (lt_min (half_pos hc.1) (by norm_num)) (lt_min (half_pos hδ_f_pos) (half_pos hδ_s_pos))
  have hc₀_le_c : c₀ ≤ c := ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith [hc.1])
  have hc₀_le_eighth : c₀ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₀_lt_δf : c₀ < δ_f :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_f_pos)
  have hc₀_lt_δs : c₀ < δ_s :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ_s_pos)
  have hg_exp : IsTwoSidedExpansiveWith c₀ g := by
    refine ⟨hc₀_pos, fun {p q} hpq ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n p
    have hq_ball : q ∈ Metric.ball (euclideanTorusMk n x) (1 / 4) := by
      have h0 := hpq 0
      simp only [zpow_zero, Homeomorph.one_apply] at h0
      rw [Metric.mem_ball, dist_comm]
      linarith
    obtain ⟨y, hy_ball, hy_mk⟩ := (bijOn_euclideanTorusMk_ball x (τ := 1 / 4) le_rfl).2.2 hq_ball
    subst hy_mk
    have h0 : dist x y ≤ c₀ := by
      have hdist_le : dist x y ≤ 1 / 2 := by
        rw [dist_comm]; linarith [Metric.mem_ball.mp hy_ball]
      rw [← dist_euclideanTorusMk_eq_of_dist_le_half hdist_le]
      simpa only [zpow_zero, Homeomorph.one_apply] using hpq 0
    have hpos : ∀ k : ℕ, dist ((gLift ^ (k : ℤ)) x) ((gLift ^ (k : ℤ)) y) ≤ c₀ := fun k ↦ by
      induction k with
      | zero => simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using h0
      | succ k ih =>
        have hstep : dist (gLift ((gLift ^ (k : ℤ)) x)) (gLift ((gLift ^ (k : ℤ)) y)) < 1 / 4 :=
          hδ_f (ih.trans_lt hc₀_lt_δf)
        have heq1 : ∀ z, (gLift ^ ((k + 1 : ℕ) : ℤ)) z = gLift ((gLift ^ (k : ℤ)) z) := fun z ↦ by
          rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
        rw [heq1, heq1]
        rw [← dist_euclideanTorusMk_eq_of_dist_le_half (by linarith)]
        rw [← heq1, ← heq1, toralLift_zpow_semiconj hlift, toralLift_zpow_semiconj hlift]
        exact hpq ((k + 1 : ℕ) : ℤ)
    have hneg : ∀ k : ℕ, dist ((gLift ^ (-(k : ℤ))) x) ((gLift ^ (-(k : ℤ))) y) ≤ c₀ := fun k ↦ by
      induction k with
      | zero => simpa only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] using h0
      | succ k ih =>
        have hstep : dist (gLift.symm ((gLift ^ (-(k : ℤ))) x))
            (gLift.symm ((gLift ^ (-(k : ℤ))) y)) < 1 / 4 :=
          hδ_s (ih.trans_lt hc₀_lt_δs)
        have heq1 : ∀ z, (gLift ^ (-((k + 1 : ℕ) : ℤ))) z =
            gLift.symm ((gLift ^ (-(k : ℤ))) z) := fun z ↦ by
          rw [show -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) by omega,
            homeomorph_zpow_add_apply, _root_.zpow_neg_one]
          rfl
        rw [heq1, heq1]
        rw [← dist_euclideanTorusMk_eq_of_dist_le_half (by linarith)]
        rw [← heq1, ← heq1, toralLift_zpow_semiconj hlift, toralLift_zpow_semiconj hlift]
        exact hpq (-((k + 1 : ℕ) : ℤ))
    have hall : ∀ k : ℤ, dist ((gLift ^ k) x) ((gLift ^ k) y) ≤ c := fun k ↦ by
      cases k with
      | ofNat m => exact (hpos m).trans hc₀_le_c
      | negSucc m =>
        rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl]
        exact (hneg (m + 1)).trans hc₀_le_c
    rw [hc.2 hall]
  have hg_shad : HasTwoSidedShadowing g := by
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hshad ε hε
    obtain ⟨δ_s', hδ_s'_pos, _⟩ := huc_s (min δ₀ (1 / 4)) (lt_min hδ₀_pos (by norm_num))
    let δ : ℝ := min (min δ₀ (1 / 4)) δ_s'
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos (by norm_num)) hδ_s'_pos
    refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
    have hlift_step_pos : ∀ (x : EuclideanSpace ℝ (Fin n)) (m : ℤ),
        euclideanTorusMk n x = ξ m →
        ∃ y : EuclideanSpace ℝ (Fin n), euclideanTorusMk n y = ξ (m + 1) ∧ dist (gLift x) y < δ :=
      fun x m hx ↦ by
        have hmem : ξ (m + 1) ∈ Metric.ball (euclideanTorusMk n (gLift x)) δ := by
          rw [Metric.mem_ball, hlift x, hx, dist_comm]; exact hξ.2 m
        obtain ⟨y, hy_ball, hy_mk⟩ :=
          (bijOn_euclideanTorusMk_ball (gLift x) (τ := δ)
            (((min_le_left _ _).trans (min_le_right _ _)))).2.2 hmem
        exact ⟨y, hy_mk, by rwa [Metric.mem_ball, dist_comm] at hy_ball⟩
    have hlift_step_neg : ∀ (x : EuclideanSpace ℝ (Fin n)) (m : ℤ),
        euclideanTorusMk n x = ξ m →
        ∃ y : EuclideanSpace ℝ (Fin n), euclideanTorusMk n y = ξ (m - 1) ∧ dist (gLift y) x < δ :=
      fun x m hx ↦ by
        have hdist : dist (g (ξ (m - 1))) (euclideanTorusMk n x) < δ := by
          rw [hx]; simpa only [sub_add_cancel] using hξ.2 (m - 1)
        have hmem : g (ξ (m - 1)) ∈ Metric.ball (euclideanTorusMk n x) δ := by
          rw [Metric.mem_ball]; exact hdist
        obtain ⟨w, hw_ball, hw_mk⟩ :=
          (bijOn_euclideanTorusMk_ball x (τ := δ)
            (((min_le_left _ _).trans (min_le_right _ _)))).2.2 hmem
        refine ⟨gLift.symm w, ?_, ?_⟩
        · apply g.injective
          rw [← hlift (gLift.symm w), gLift.apply_symm_apply, hw_mk]
        · rw [gLift.apply_symm_apply]
          exact Metric.mem_ball.mp hw_ball
    obtain ⟨x₀, hx₀⟩ := surjective_euclideanTorusMk n (ξ 0)
    let hpos_rec :
        ∀ k : ℕ, {x : EuclideanSpace ℝ (Fin n) // euclideanTorusMk n x = ξ (k : ℤ)} :=
      Nat.rec ⟨x₀, hx₀⟩ fun k ih ↦
        let h := hlift_step_pos ih.1 (k : ℤ) ih.2
        ⟨h.choose, h.choose_spec.1⟩
    let hneg_rec :
        ∀ k : ℕ, {x : EuclideanSpace ℝ (Fin n) // euclideanTorusMk n x = ξ (-(k : ℤ))} :=
      Nat.rec ⟨x₀, by simpa using hx₀⟩ fun k ih ↦
        let h := hlift_step_neg ih.1 (-(k : ℤ)) ih.2
        ⟨h.choose, by
          simpa [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega] using h.choose_spec.1⟩
    let xiLift : ℤ → EuclideanSpace ℝ (Fin n) := fun m ↦
      match m with
      | Int.ofNat k => (hpos_rec k).1
      | Int.negSucc k => (hneg_rec (k + 1)).1
    have hxiLift_mk : ∀ m : ℤ, euclideanTorusMk n (xiLift m) = ξ m := fun m ↦ by
      cases m with
      | ofNat k => exact (hpos_rec k).2
      | negSucc k => exact (hneg_rec (k + 1)).2
    have hxiLift_po : IsTwoSidedPseudoOrbit gLift δ₀ xiLift := by
      refine ⟨hδ₀_pos, fun m ↦ ?_⟩
      cases m with
      | ofNat k =>
        change dist (gLift (hpos_rec k).1) (hpos_rec (k + 1)).1 < δ₀
        have hstep := (hlift_step_pos (hpos_rec k).1 (k : ℤ) (hpos_rec k).2).choose_spec.2
        exact hstep.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      | negSucc k =>
        cases k with
        | zero =>
          change dist (gLift (hneg_rec 1).1) (hpos_rec 0).1 < δ₀
          have hstep := (hlift_step_neg (hneg_rec 0).1 (-(0 : ℤ)) (hneg_rec 0).2).choose_spec.2
          exact hstep.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        | succ k =>
          change dist (gLift (hneg_rec (k + 2)).1) (hneg_rec (k + 1)).1 < δ₀
          have hstep := (hlift_step_neg (hneg_rec (k + 1)).1 (-((k + 1 : ℕ) : ℤ))
            (hneg_rec (k + 1)).2).choose_spec.2
          exact hstep.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨zLift, -, hzLift⟩ := hδ₀ xiLift hxiLift_po
    refine ⟨euclideanTorusMk n zLift, hε, fun m ↦ ?_⟩
    rw [← toralLift_zpow_semiconj hlift, ← hxiLift_mk m]
    exact (dist_euclideanTorusMk_le _ _).trans_lt (hzLift m)
  exact ⟨⟨c₀, hg_exp⟩, hg_shad⟩

/-- Given a topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` with lift `fLift` and matrix `A`, and
an `A`-invariant additive homomorphism `σ : (Fin n → ℤ) →+ ZMod 2`, there exist integer matrices
`P, B` (`P.det ∈ {1, 2}`, `ker σ = range (P *ᵥ ·)`, `A * P = P * B`, `|B.det| = 1`) and a lifted
topological Anosov homeomorphism `fHat : 𝕋^n ≃ₜ 𝕋^n` with universal-cover lift
`fHatLift = L_P⁻¹ ∘ fLift ∘ L_P` and matrix `B`. -/
theorem exists_sublattice_cover_toralAnosov {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (hTA : IsTopologicalAnosov f)
    (σ : (Fin n → ℤ) →+ ZMod 2) (hσA : ∀ k, σ (A *ᵥ k) = σ k) :
    ∃ (P B : Matrix (Fin n) (Fin n) ℤ)
      (eP : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (fHat : EuclideanTorus n ≃ₜ EuclideanTorus n)
      (fHatLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
      (P.det = 1 ∨ P.det = 2) ∧
      (∀ v : Fin n → ℤ, σ v = 0 ↔ ∃ k, P *ᵥ k = v) ∧
      A * P = P * B ∧ |B.det| = 1 ∧
      (∀ x, eP x = euclideanMatrixCLM P x) ∧
      (∀ x, fHatLift x = eP.symm (fLift (eP x))) ∧
      (∀ x, euclideanTorusMk n (fHatLift x) = fHat (euclideanTorusMk n x)) ∧
      (∀ x k, fHatLift (x + euclideanIntCastHom n k) =
        fHatLift x + euclideanIntCastHom n (B *ᵥ k)) ∧
      IsTopologicalAnosov fHat := by
  obtain ⟨P, B, hP_det, hker, hAP_PB, hB_det⟩ := exists_index_le_two_sublattice_matrix hA σ hσA
  have hP_ne : P.det ≠ 0 := by rcases hP_det with h | h <;> omega
  let eP := euclideanIntMatrixCLE_of_det_ne_zero hP_ne
  have heP_apply : ∀ x, eP x = euclideanMatrixCLM P x := fun _ ↦ rfl
  let fHatLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (eP.toHomeomorph.trans fLift).trans eP.symm.toHomeomorph
  have hfHatLift_apply : ∀ x, fHatLift x = eP.symm (fLift (eP x)) := fun _ ↦ rfl
  have hfHat_eq : ∀ x k, fHatLift (x + euclideanIntCastHom n k) =
      fHatLift x + euclideanIntCastHom n (B *ᵥ k) := fun x k ↦ by
    rw [hfHatLift_apply, hfHatLift_apply, map_add, heP_apply (euclideanIntCastHom n k),
      euclideanMatrixCLM_euclideanIntCastHom, heq, map_add]
    congr 1
    apply eP.injective
    rw [eP.apply_symm_apply, heP_apply, euclideanMatrixCLM_euclideanIntCastHom,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAP_PB]
  have hfHat_symm_eq : ∀ x k, fHatLift.symm (x + euclideanIntCastHom n k) =
      fHatLift.symm x + euclideanIntCastHom n (unimodularInvMatrix B *ᵥ k) :=
    toralLift_symm_equivariant hB_det hfHat_eq
  let q : C(EuclideanSpace ℝ (Fin n), EuclideanTorus n) :=
    ⟨euclideanTorusMk n, continuous_euclideanTorusMk n⟩
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
  have hfac_of_eq : ∀ (h : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
      (M : Matrix (Fin n) (Fin n) ℤ),
      (∀ x k, h (x + euclideanIntCastHom n k) = h x + euclideanIntCastHom n (M *ᵥ k)) →
      Function.FactorsThrough (q.comp h) q := fun h M hM x y hxy ↦ by
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hxy
    have hx : x = y + euclideanIntCastHom n k := eq_add_of_sub_eq' hk.symm
    change euclideanTorusMk n (h x) = euclideanTorusMk n (h y)
    rw [hx, hM]
    exact euclideanTorusMk_eq_iff.mpr (by simp)
  let cFwd : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fHatLift, fHatLift.continuous⟩
  let cBwd : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fHatLift.symm, fHatLift.symm.continuous⟩
  have hfac_fwd := hfac_of_eq cFwd B hfHat_eq
  have hfac_bwd := hfac_of_eq cBwd (unimodularInvMatrix B) hfHat_symm_eq
  let fwd : C(EuclideanTorus n, EuclideanTorus n) := hq.lift (q.comp cFwd) hfac_fwd
  let bwd : C(EuclideanTorus n, EuclideanTorus n) := hq.lift (q.comp cBwd) hfac_bwd
  have hfwd_mk : ∀ x, fwd (euclideanTorusMk n x) = euclideanTorusMk n (fHatLift x) := fun x ↦
    DFunLike.congr_fun (hq.lift_comp (q.comp cFwd) hfac_fwd) x
  have hbwd_mk : ∀ x, bwd (euclideanTorusMk n x) = euclideanTorusMk n (fHatLift.symm x) := fun x ↦
    DFunLike.congr_fun (hq.lift_comp (q.comp cBwd) hfac_bwd) x
  let fHat : EuclideanTorus n ≃ₜ EuclideanTorus n :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p ↦ by
        obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n p
        rw [hfwd_mk, hbwd_mk, fHatLift.symm_apply_apply]
      right_inv := fun p ↦ by
        obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n p
        rw [hbwd_mk, hfwd_mk, fHatLift.apply_symm_apply]
      continuous_toFun := fwd.continuous
      continuous_invFun := bwd.continuous }
  have hconj_zpow : ∀ (m : ℤ) (x : EuclideanSpace ℝ (Fin n)),
      (fHatLift ^ m) x = eP.symm ((fLift ^ m) (eP x)) := fun m x ↦ by
    have hsemi : Function.Semiconj eP.toEquiv fHatLift fLift := fun z ↦ by
      simp [fHatLift]
    have hz : eP ((fHatLift ^ m) x) = (fLift ^ m) (eP x) :=
      semiconj_homeomorph_zpow (e := eP.toEquiv) hsemi m x
    exact (eP.symm_apply_eq.mpr hz.symm).symm
  have hclm_bound : ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (u v : EuclideanSpace ℝ (Fin n)),
      dist (L u) (L v) ≤ (‖L‖ + 1) * dist u v := fun L u v ↦ by
    rw [dist_eq_norm, ← map_sub]
    have hle := L.le_opNorm (u - v)
    rw [← dist_eq_norm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  let L1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := eP.toContinuousLinearMap
  let L2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    eP.symm.toContinuousLinearMap
  have hC1 : 0 < ‖L1‖ + 1 := by positivity
  have hC2 : 0 < ‖L2‖ + 1 := by positivity
  have hexp_lift : IsTwoSidedExpansive fHatLift := by
    obtain ⟨c, hc⟩ := hTA.1
    have hfLift_exp := isTwoSidedExpansiveWith_toralLift hlift hc
    let c' : ℝ := (min c (1 / 4)) / (‖L1‖ + 1)
    refine ⟨c', div_pos hfLift_exp.1 hC1, fun {x y} hxy ↦ ?_⟩
    apply eP.injective
    apply hfLift_exp.2
    intro k
    have h1 : dist ((fLift ^ k) (eP x)) ((fLift ^ k) (eP y)) =
        dist (L1 ((fHatLift ^ k) x)) (L1 ((fHatLift ^ k) y)) := by
      rw [hconj_zpow, hconj_zpow]
      dsimp only [L1, ContinuousLinearEquiv.coe_coe]
      rw [eP.apply_symm_apply, eP.apply_symm_apply]
    rw [h1]
    calc dist (L1 ((fHatLift ^ k) x)) (L1 ((fHatLift ^ k) y))
        ≤ (‖L1‖ + 1) * dist ((fHatLift ^ k) x) ((fHatLift ^ k) y) := hclm_bound L1 _ _
      _ ≤ (‖L1‖ + 1) * c' := mul_le_mul_of_nonneg_left (hxy k) hC1.le
      _ = min c (1 / 4) := mul_div_cancel₀ _ hC1.ne'
  have hshad_lift : HasTwoSidedShadowing fHatLift := by
    have hfLift_shad := hasTwoSidedShadowing_toralLift hA hlift heq hTA.2
    intro ε hε
    let ε' : ℝ := ε / (‖L2‖ + 1)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := hfLift_shad ε' (div_pos hε hC2)
    let δ : ℝ := δ' / (‖L1‖ + 1)
    refine ⟨δ, div_pos hδ'_pos hC1, fun ξ hξ ↦ ?_⟩
    have hpo : IsTwoSidedPseudoOrbit fLift δ' (fun m ↦ eP (ξ m)) := ⟨hδ'_pos, fun m ↦ by
      have h1 : fLift (eP (ξ m)) = L1 (fHatLift (ξ m)) := by
        rw [hfHatLift_apply]
        dsimp only [L1, ContinuousLinearEquiv.coe_coe]
        rw [eP.apply_symm_apply]
      rw [h1]
      calc dist (L1 (fHatLift (ξ m))) (L1 (ξ (m + 1)))
          ≤ (‖L1‖ + 1) * dist (fHatLift (ξ m)) (ξ (m + 1)) := hclm_bound L1 _ _
        _ < (‖L1‖ + 1) * δ := mul_lt_mul_of_pos_left (hξ.2 m) hC1
        _ = δ' := mul_div_cancel₀ _ hC1.ne'⟩
    obtain ⟨w, -, hw⟩ := hδ' (fun m ↦ eP (ξ m)) hpo
    refine ⟨eP.symm w, hε, fun m ↦ ?_⟩
    rw [hconj_zpow, eP.apply_symm_apply]
    have h1 : ξ m = L2 (eP (ξ m)) := (eP.symm_apply_apply _).symm
    conv_lhs => rw [h1]
    calc dist (L2 ((fLift ^ m) w)) (L2 (eP (ξ m)))
        ≤ (‖L2‖ + 1) * dist ((fLift ^ m) w) (eP (ξ m)) := hclm_bound L2 _ _
      _ < (‖L2‖ + 1) * ε' := mul_lt_mul_of_pos_left (hw m) hC2
      _ = ε := mul_div_cancel₀ _ hC2.ne'
  have hfHat_TA : IsTopologicalAnosov fHat :=
    isTopologicalAnosov_of_toralLift hB_det (fun x ↦ (hfwd_mk x).symm)
      hfHat_eq hexp_lift hshad_lift
  exact ⟨P, B, eP, fHat, fHatLift, hP_det, hker, hAP_PB, hB_det, heP_apply, hfHatLift_apply,
    fun x ↦ (hfwd_mk x).symm, hfHat_eq, hfHat_TA⟩

end SublatticeCovers

end Dynamics

