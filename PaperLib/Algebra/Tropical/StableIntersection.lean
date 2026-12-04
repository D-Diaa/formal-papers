/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.BalancedFan.Balancing
public import PaperLib.Algebra.Tropical.BalancedFan.HypersurfaceComplex
public import PaperLib.Algebra.Tropical.BalancedFan.RationalCone

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Toric.Algebraic.Cone.Inf

/-!
# Osserman–Payne Codimension Subadditivity and Fulton–Sturmfels Stable Intersection

This module develops rational cone intersections (`PaperLib.PointedCone.IsRationalCone.inf`),
Osserman–Payne codimension subadditivity
(`PaperLib.WeightedConeComplex.complexCodim_interSubspace_le`
and unconditional tropical hypersurface specialization
`PaperLib.WeightedConeComplex.complexCodim_interSubspace_hypersurfaceComplex_le`), stable cone
pairs (`PaperLib.PointedCone.IsStableConePair`), cone lattice indices
(`PaperLib.PointedCone.coneLatticeIndex`), generic shift vectors
(`PaperLib.WeightedConeComplex.IsGenericShift`), and Fulton–Sturmfels tropical stable intersection
(`PaperLib.WeightedConeComplex.stableInter`) in $\mathbb{R}^n$:

1. **Rational Cone Intersections**:
   `PaperLib.PointedCone.IsRationalCone.inf` proves that the binary intersection $\sigma \sqcap
   \tau$ of two rational cones in $\mathbb{R}^n$ is rational via Gordan's lemma on nonnegative
   integer relations.
2. **Osserman–Payne Codimension Subadditivity**:
   `PaperLib.WeightedConeComplex.complexCodim_interSubspace_le` establishes
   $\mathrm{codim}(\mathcal{F} \cap L) \le \mathrm{codim}(\mathcal{F}) + (n - \dim_{\mathbb{R}}(L))$
   from recession covering $|\mathcal{F}| + \mathcal{L} = \mathbb{R}^n$ along $\mathcal{L} \le L$ of
   dimension $\le \mathrm{codim}(\mathcal{F})$, and
   `PaperLib.WeightedConeComplex.complexCodim_interSubspace_hypersurfaceComplex_le` proves the bound
   unconditionally for every tropical hypersurface complex $\mathcal{F}_A$ and subspace $L$.
3. **Stable Cone Pairs, Lattice Index Multiplicities, and Stable Fan Intersection**:
   `PaperLib.PointedCone.IsStableConePair`, `PaperLib.PointedCone.coneLatticeIndex`,
   `PaperLib.WeightedConeComplex.IsGenericShift`, and `PaperLib.WeightedConeComplex.stableInter`
   prove span intersection compatibility $\mathrm{span}(C_1 \cap C_2) = \mathrm{span}(C_1) \cap
   \mathrm{span}(C_2)$, codimension additivity, positivity of $[\mathbb{Z}^n : N_{C_1} + N_{C_2}]$
   for rational cones spanning $\mathbb{R}^n$, existence of generic shifts for rational complexes,
   positivity and rationality of stable-intersection facets, purity and codimension additivity of
   $\mathcal{F}_1 \cap_{\mathrm{st}}^v \mathcal{F}_2$, unit self-intersection weight of the planar
   tropical line under every generic shift, and exact index-$2$ planar witnesses on $\mathbb{R}^2$.

## Main declarations

- `PaperLib.PointedCone.IsRationalCone.inf`: closure of rational cones in $\mathbb{R}^n$ under `⊓`
- `PaperLib.WeightedConeComplex.complexCodim_interSubspace_le`,
  `PaperLib.WeightedConeComplex.complexCodim_interSubspace_hypersurfaceComplex_le`: Osserman–Payne
  codimension subadditivity and unconditional $\mathcal{F}_A \cap L$ bound
- `PaperLib.PointedCone.IsStableConePair`, `PaperLib.PointedCone.IsStableConePair.coneSpan_inf`,
  `PaperLib.PointedCone.IsStableConePair.coneCodim_inf`: stable cone pairs, span intersection, and
  codimension additivity
- `PaperLib.PointedCone.coneLatticeIndex`, `PaperLib.PointedCone.coneLatticeIndex_pos`,
  `PaperLib.PointedCone.IsStableConePair.coneLatticeIndex_pos`: lattice index multiplicity
  $[\mathbb{Z}^n : N_{C_1} + N_{C_2}]$ and positivity
- `PaperLib.WeightedConeComplex.IsGenericShift`,
  `PaperLib.WeightedConeComplex.exists_isGenericShift`,
  `PaperLib.WeightedConeComplex.stableInter`,
  `PaperLib.WeightedConeComplex.isRationalCone_of_mem_cones_stableInter`,
  `PaperLib.WeightedConeComplex.weight_pos_of_mem_cones_stableInter`,
  `PaperLib.WeightedConeComplex.isPureComplex_stableInter`,
  `PaperLib.WeightedConeComplex.complexCodim_stableInter`,
  `PaperLib.WeightedConeComplex.weight_bot_stableInter_standardTropLineFan2D_of_isGenericShift`:
  Fulton–Sturmfels tropical stable intersection
- `PaperLib.PointedCone.exists_isStableConePair_index_two_nontrivial`,
  `PaperLib.PointedCone.exists_not_isStableConePair_nontrivial`: planar diagonal-line witnesses on
  nontrivial $\mathbb{R}^2$
-/

public section

namespace PaperLib

namespace PointedCone

open _root_.PointedCone

variable {n : ℕ}

/-- The intersection $\sigma \sqcap \tau$ of two rational cones in $\mathbb{R}^n$ is rational. -/
theorem IsRationalCone.inf {σ τ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) (hτ : τ.IsRationalCone) : (σ ⊓ τ).IsRationalCone :=
  TauCeti.Toric.IsLatticeRational.inf
    isIntegralLattice_intVecToRealAddHom.isBaseChange.liftBaseChange_injective hσ hτ

end PointedCone

namespace WeightedConeComplex

open _root_.WeightedConeComplex
open scoped Pointwise

variable {n m : ℕ}

/-- **Osserman–Payne Codimension Subadditivity**: if $\mathcal{L} \le L \le \mathbb{R}^n$ satisfy
$|\mathcal{F}| + \mathcal{L} = \mathbb{R}^n$ and $\dim_{\mathbb{R}}(\mathcal{L}) \le
\mathrm{codim}(\mathcal{F})$, then
$\mathrm{codim}(\mathcal{F} \cap L) \le \mathrm{codim}(\mathcal{F}) +
(n - \dim_{\mathbb{R}}(L))$. -/
theorem complexCodim_interSubspace_le (F : _root_.WeightedConeComplex n)
    {ℒ L : Submodule ℝ (Fin n → ℝ)} (hℒL : ℒ ≤ L)
    (hcov : F.support + (ℒ : Set (Fin n → ℝ)) = Set.univ)
    (hdim : Module.finrank ℝ ℒ ≤ F.complexCodim) :
    (F.interSubspace L).complexCodim ≤ F.complexCodim + (n - Module.finrank ℝ L) := by
  have hdimL : Module.finrank ℝ L ≤ (F.interSubspace L).complexDim + Module.finrank ℝ ℒ := by
    by_contra! hlt
    let W : _root_.PointedCone ℝ (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ) := fun D ↦ D.coneSpan ⊔ ℒ
    have hW : ∀ D ∈ (F.interSubspace L).cones, ¬ (L ≤ W D) := by
      intro D hD hle
      have hD_le := coneDim_le_complexDim hD
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq D.coneSpan ℒ
      rw [← _root_.PointedCone.coneDim_def] at hgrass
      have hmono := Submodule.finrank_mono hle
      dsimp only [W] at hmono
      omega
    obtain ⟨x, hxL, hx_not⟩ := Submodule.exists_mem_and_forall_notMem (F.interSubspace L).cones hW
    have hx_univ : x ∈ F.support + (ℒ : Set (Fin n → ℝ)) := by rw [hcov]; trivial
    rcases Set.mem_add.mp hx_univ with ⟨y, hyF, z, hzℒ, rfl⟩
    have hyL : y ∈ L := by
      have hsub := L.sub_mem hxL (hℒL hzℒ)
      simpa using hsub
    have hy_inter : y ∈ (F.interSubspace L).support := by
      rw [support_interSubspace]
      exact ⟨hyF, hyL⟩
    rcases mem_support_iff.mp hy_inter with ⟨D, hD, hyD⟩
    exact hx_not D hD (Submodule.add_mem _ (Submodule.mem_sup_left (D.subset_coneSpan hyD))
      (Submodule.mem_sup_right hzℒ))
  have hL_le : Module.finrank ℝ L ≤ n := (Submodule.finrank_le L).trans (by simp)
  rw [complexCodim_def]
  omega

/-- **Unconditional Osserman–Payne Bound for $\mathcal{F}_A$**: for every configuration
$A : \mathrm{Fin}\,m \to \mathbb{R}^n$ and every linear subspace $L \le \mathbb{R}^n$,
$\mathrm{codim}(\mathcal{F}_A \cap L) \le \mathrm{codim}(\mathcal{F}_A) +
(n - \dim_{\mathbb{R}}(L))$. -/
theorem complexCodim_interSubspace_hypersurfaceComplex_le (A : Fin m → Fin n → ℝ)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ((TropicalPolynomial.hypersurfaceComplex A).interSubspace L).complexCodim ≤
      (TropicalPolynomial.hypersurfaceComplex A).complexCodim + (n - Module.finrank ℝ L) := by
  let FA := TropicalPolynomial.hypersurfaceComplex A
  by_cases hex : ∃ j₁ j₂ : Fin m, A j₁ ≠ A j₂
  · by_cases hsub : (L : Set (Fin n → ℝ)) ⊆ FA.support
    · have hdimL : Module.finrank ℝ L ≤ (FA.interSubspace L).complexDim := by
        by_contra! hlt
        have hW : ∀ D ∈ (FA.interSubspace L).cones, ¬ (L ≤ D.coneSpan) := by
          intro D hD hle
          have hD_le := coneDim_le_complexDim hD
          have hmono := Submodule.finrank_mono hle
          rw [← _root_.PointedCone.coneDim_def] at hmono
          omega
        obtain ⟨x, hxL, hx_not⟩ :=
          Submodule.exists_mem_and_forall_notMem (FA.interSubspace L).cones hW
        have hx_supp : x ∈ (FA.interSubspace L).support := by
          rw [support_interSubspace]
          exact ⟨hsub hxL, hxL⟩
        rcases mem_support_iff.mp hx_supp with ⟨D, hD, hxD⟩
        exact hx_not D hD (D.subset_coneSpan hxD)
      dsimp only [FA] at hdimL
      rw [complexCodim_def]
      omega
    · obtain ⟨v, hvL, hv_not⟩ := Set.not_subset.mp hsub
      let ℒ : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {v}
      have hℒL : ℒ ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
      have hcov : FA.support + (ℒ : Set (Fin n → ℝ)) = Set.univ :=
        TropicalPolynomial.support_hypersurfaceComplex_add_span_singleton_eq_univ_of_notMem
          hex hv_not
      have hdimℒ : Module.finrank ℝ ℒ ≤ FA.complexCodim := by
        dsimp only [FA]
        rw [TropicalPolynomial.complexCodim_hypersurfaceComplex hex]
        simpa [ℒ] using finrank_span_le_card (R := ℝ) ({v} : Set (Fin n → ℝ))
      exact complexCodim_interSubspace_le FA hℒL hcov hdimℒ
  · have hemp : FA.cones = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      exact mt (TropicalPolynomial.cones_hypersurfaceComplex_nonempty_iff A).mp hex
    have hcodimFA : FA.complexCodim = n := by
      rw [complexCodim_def, complexDim_def, hemp]
      simp
    rw [hcodimFA, complexCodim_def]
    omega

end WeightedConeComplex

namespace PointedCone

open _root_.PointedCone

variable {n : ℕ}

/-- A pair $(C_1, C_2)$ of pointed cones in $\mathbb{R}^n$ is a *stable cone pair*
(`PaperLib.PointedCone.IsStableConePair`) if $\dim_{\mathbb{R}}(\mathrm{span}_{\mathbb{R}}(C_1) +
\mathrm{span}_{\mathbb{R}}(C_2)) = n$ and $\dim(C_1 \cap C_2) + n = \dim(C_1) + \dim(C_2)$. -/
@[expose]
def IsStableConePair (C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)) : Prop :=
  Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) = n ∧
    (C₁ ⊓ C₂).coneDim + n = C₁.coneDim + C₂.coneDim

/-- Definitional unfolding of `PaperLib.PointedCone.IsStableConePair`. -/
lemma isStableConePair_def (C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)) :
    IsStableConePair C₁ C₂ =
      (Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) = n ∧
        (C₁ ⊓ C₂).coneDim + n = C₁.coneDim + C₂.coneDim) := rfl

/-- Characterization of `PaperLib.PointedCone.IsStableConePair`. -/
@[grind =] lemma isStableConePair_iff {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)} :
    IsStableConePair C₁ C₂ ↔
      Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) = n ∧
        (C₁ ⊓ C₂).coneDim + n = C₁.coneDim + C₂.coneDim := Iff.rfl

/-- Symmetry of `PaperLib.PointedCone.IsStableConePair`. -/
theorem IsStableConePair.symm {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (h : IsStableConePair C₁ C₂) : IsStableConePair C₂ C₁ := by
  rcases h with ⟨hspan, hdim⟩
  exact ⟨by rwa [sup_comm], by rw [inf_comm, add_comm C₂.coneDim]; exact hdim⟩

/-- Cone lattice index multiplicity $m_{\mathbb{Z}}(C_1, C_2) := [\mathbb{Z}^n : N_{C_1} + N_{C_2}]
\in \mathbb{N}$. -/
@[expose]
noncomputable def coneLatticeIndex (C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)) : ℕ :=
  (C₁.coneLattice ⊔ C₂.coneLattice).index

/-- Explicit subgroup-index formula for `PaperLib.PointedCone.coneLatticeIndex`. -/
lemma coneLatticeIndex_def (C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)) :
    coneLatticeIndex C₁ C₂ = (C₁.coneLattice ⊔ C₂.coneLattice).index := rfl

/-- Symmetry of the cone lattice index multiplicity:
$m_{\mathbb{Z}}(C_1, C_2) = m_{\mathbb{Z}}(C_2, C_1)$. -/
theorem coneLatticeIndex_comm (C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)) :
    coneLatticeIndex C₁ C₂ = coneLatticeIndex C₂ C₁ := by
  rw [coneLatticeIndex_def, coneLatticeIndex_def, sup_comm]

/-- For every stable cone pair $(C_1, C_2)$, $\mathrm{span}_{\mathbb{R}}(C_1) \sqcup
\mathrm{span}_{\mathbb{R}}(C_2) = \top$. -/
theorem IsStableConePair.coneSpan_sup_eq_top {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (h : IsStableConePair C₁ C₂) :
    (C₁.coneSpan ⊔ C₂.coneSpan : Submodule ℝ (Fin n → ℝ)) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (h.1.trans (Module.finrank_fin_fun ℝ).symm)

/-- Every stable cone pair $(C_1, C_2)$ satisfies $\mathrm{span}_{\mathbb{R}}(C_1 \sqcap C_2) =
\mathrm{span}_{\mathbb{R}}(C_1) \sqcap \mathrm{span}_{\mathbb{R}}(C_2)$. -/
theorem IsStableConePair.coneSpan_inf {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (h : IsStableConePair C₁ C₂) :
    (C₁ ⊓ C₂).coneSpan = C₁.coneSpan ⊓ C₂.coneSpan := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C₁.coneSpan C₂.coneSpan
  rw [h.1, ← coneDim_def, ← coneDim_def] at hgrass
  have hdim := h.2
  have heq : Module.finrank ℝ (C₁ ⊓ C₂).coneSpan =
      Module.finrank ℝ ↥(C₁.coneSpan ⊓ C₂.coneSpan) := by
    rw [← coneDim_def]; omega
  exact Submodule.eq_of_le_of_finrank_eq (coneSpan_inf_le C₁ C₂) heq

/-- Every stable cone pair $(C_1, C_2)$ satisfies $\mathrm{codim}(C_1 \sqcap C_2) =
\mathrm{codim}(C_1) + \mathrm{codim}(C_2)$. -/
theorem IsStableConePair.coneCodim_inf {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (h : IsStableConePair C₁ C₂) :
    (C₁ ⊓ C₂).coneCodim = C₁.coneCodim + C₂.coneCodim := by
  have h1 := C₁.coneDim_le
  have h2 := C₂.coneDim_le
  have h12 := (C₁ ⊓ C₂).coneDim_le
  have hdim := h.2
  rw [coneCodim_def, coneCodim_def, coneCodim_def]
  omega

private lemma addSubgroup_index_pos_of_span_intVecToReal_eq_top
    {H : AddSubgroup (Fin n → ℤ)}
    (hspan : Submodule.span ℝ (intVecToReal '' (H : Set (Fin n → ℤ))) = ⊤) :
    0 < H.index := by
  classical
  let M : Submodule ℤ (Fin n → ℤ) := H.toIntSubmodule
  let b := Module.Free.chooseBasis ℤ M
  let vR : Module.Free.ChooseBasisIndex ℤ M → (Fin n → ℝ) := fun j ↦ intVecToReal (b j).1
  have hliR : LinearIndependent ℝ vR :=
    linearIndependent_intVecToReal_comp_iff.mpr
      (b.linearIndependent.map' M.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range vR)
  have hspanR : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ W := by
    rw [← hspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    let d := b.equivFun ⟨u, hu⟩
    have hu_eq : u = ∑ j, d j • (b j).1 := by
      have hrepr : (⟨u, hu⟩ : M) = ∑ j, d j • b j := (b.sum_equivFun ⟨u, hu⟩).symm
      exact (congrArg Subtype.val hrepr).trans (map_sum M.subtype _ _)
    have huR : intVecToReal u = ∑ j, (d j : ℝ) • vR j := by
      change intVecToRealAddHom u = _
      rw [hu_eq, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_intVecToRealAddHom, intVecToReal_zsmul]
    rw [huR]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  let bR : Module.Basis (Module.Free.ChooseBasisIndex ℤ M) ℝ (Fin n → ℝ) :=
    Module.Basis.mk hliR hspanR
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = Fintype.card (Fin n) := by
    have hfr := Module.finrank_eq_card_basis bR
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm.trans (Fintype.card_fin n).symm
  let e : Module.Free.ChooseBasisIndex ℤ M ≃ Fin n := Fintype.equivOfCardEq hcard
  let v : Fin n → (Fin n → ℤ) := fun k ↦ (b (e.symm k)).1
  have hvH : ∀ k : Fin n, v k ∈ H := fun k ↦ (b (e.symm k)).2
  let bRe : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bR.reindex e
  have hbRe : ∀ k : Fin n, bRe k = intVecToReal (v k) := fun k ↦ by
    simp [bRe, bR, vR, v]
  let A : Matrix (Fin n) (Fin n) ℤ := fun i k ↦ v k i
  let AR : Matrix (Fin n) (Fin n) ℝ := fun i k ↦ (v k i : ℝ)
  let C : Matrix (Fin n) (Fin n) ℝ := fun k j ↦ bRe.equivFun (Pi.single j 1) k
  have hARC : AR * C = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hsum := congrFun (bRe.sum_equivFun (Pi.single j (1 : ℝ))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbRe, intVecToReal_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [AR, C, Pi.single_apply, mul_comm] using hsum
  have hAR_det : AR.det ≠ 0 := by
    intro h0
    have hdet1 := congrArg Matrix.det hARC
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  have hA_det : A.det ≠ 0 := by
    intro h0
    have hmap : (Int.castRingHom ℝ).mapMatrix A = AR := by ext i k; rfl
    have hcast : AR.det = (A.det : ℝ) := by
      rw [← hmap]; exact (RingHom.map_det (Int.castRingHom ℝ) A).symm
    rw [h0, Int.cast_zero] at hcast
    exact hAR_det hcast
  have hdet_mem : ∀ u : Fin n → ℤ, A.det • u ∈ H := fun u ↦ by
    let w : Fin n → ℤ := fun k ↦ ∑ j : Fin n, A.adjugate k j * u j
    have hmul : A.det • u = ∑ k : Fin n, w k • v k := by
      ext i
      have hid := congrFun (congrFun (Matrix.mul_adjugate A) i)
      calc (A.det • u) i
          = ∑ j : Fin n, ((A.det • (1 : Matrix (Fin n) (Fin n) ℤ)) i j) * u j := by
              simp [Matrix.one_apply]
        _ = ∑ j : Fin n, ((A * A.adjugate) i j) * u j := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hid j]
        _ = ∑ j : Fin n, (∑ k : Fin n, v k i * A.adjugate k j) * u j := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
        _ = ∑ k : Fin n, w k * v k i := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [w]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ k : Fin n, w k • v k) i := by
              simp [Finset.sum_apply, zsmul_eq_mul]
    rw [hmul]
    exact H.sum_mem fun k _ ↦ H.zsmul_mem (hvH k) (w k)
  let d : ℕ := A.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hA_det
  have hdZ_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd_pos
  have hd_mem : ∀ u : Fin n → ℤ, (d : ℤ) • u ∈ H := fun u ↦ by
    rcases Int.natAbs_eq A.det with h | h
    · have hd_eq : (d : ℤ) = A.det := h.symm
      rw [hd_eq]; exact hdet_mem u
    · have hd_eq : (d : ℤ) = -A.det := by omega
      rw [hd_eq, neg_smul]; exact H.neg_mem (hdet_mem u)
  let proj : (Fin n → Fin d) → ((Fin n → ℤ) ⧸ H) :=
    fun r ↦ QuotientAddGroup.mk (fun i ↦ (r i : ℤ))
  have hsurj : Function.Surjective proj := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H u =>
      let r : Fin n → Fin d := fun i ↦
        ⟨(u i % (d : ℤ)).toNat, by
          have hlt := Int.emod_lt_of_pos (u i) hdZ_pos
          have hnn := Int.emod_nonneg (u i) hdZ_pos.ne'
          omega⟩
      refine ⟨r, sub_eq_zero.mp ?_⟩
      rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      have hdiff : (fun i ↦ (r i : ℤ)) - u = -((d : ℤ) • fun i ↦ u i / (d : ℤ)) := by
        ext i
        have htonat : ((r i : ℕ) : ℤ) = u i % (d : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (u i) hdZ_pos.ne')
        have hdiv := Int.emod_def (u i) (d : ℤ)
        change ((r i : ℕ) : ℤ) - u i = -((d : ℤ) * (u i / (d : ℤ)))
        rw [htonat]; linarith
      rw [hdiff]
      exact H.neg_mem (hd_mem _)
  have : Finite ((Fin n → ℤ) ⧸ H) := Finite.of_surjective proj hsurj
  exact Nat.card_pos

/-- Whenever $C_1, C_2 \subseteq \mathbb{R}^n$ are rational cones with
$\dim_{\mathbb{R}}(\mathrm{span}_{\mathbb{R}}(C_1) + \mathrm{span}_{\mathbb{R}}(C_2)) = n$, their
cone lattice index $m_{\mathbb{Z}}(C_1, C_2) = [\mathbb{Z}^n : N_{C_1} + N_{C_2}]$ is strictly
positive. -/
theorem coneLatticeIndex_pos {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (h₁ : C₁.IsRationalCone) (h₂ : C₂.IsRationalCone)
    (hspan : Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) = n) :
    0 < coneLatticeIndex C₁ C₂ := by
  rw [coneLatticeIndex_def]
  apply addSubgroup_index_pos_of_span_intVecToReal_eq_top
  refine top_unique ?_
  have htop : (C₁.coneSpan ⊔ C₂.coneSpan : Submodule ℝ (Fin n → ℝ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan.trans (Module.finrank_fin_fun ℝ).symm)
  rw [← htop]
  refine sup_le ?_ ?_
  · rw [← h₁.span_image_coneLattice]
    exact Submodule.span_mono (Set.image_mono (le_sup_left : C₁.coneLattice ≤ _))
  · rw [← h₂.span_image_coneLattice]
    exact Submodule.span_mono (Set.image_mono (le_sup_right : C₂.coneLattice ≤ _))

/-- For every stable cone pair $(C_1, C_2)$ of rational cones, $m_{\mathbb{Z}}(C_1, C_2) > 0$. -/
theorem IsStableConePair.coneLatticeIndex_pos {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    (h : IsStableConePair C₁ C₂) (h₁ : C₁.IsRationalCone) (h₂ : C₂.IsRationalCone) :
    0 < coneLatticeIndex C₁ C₂ :=
  PaperLib.PointedCone.coneLatticeIndex_pos h₁ h₂ h.1

end PointedCone

namespace WeightedConeComplex

open _root_.WeightedConeComplex
open scoped Pointwise

variable {n : ℕ}

/-- A vector $v \in \mathbb{R}^n$ is a *generic shift* for weighted cone complexes
$\mathcal{F}_1, \mathcal{F}_2$ (`PaperLib.WeightedConeComplex.IsGenericShift`) if $v$ avoids
every proper linear subspace $\mathrm{span}_{\mathbb{R}}(\tau_1) +$
$\mathrm{span}_{\mathbb{R}}(\tau_2) \subsetneq \mathbb{R}^n$ spanned by faces
$\tau_1 \in \mathrm{faceClosure}(\mathcal{F}_1)$ and
$\tau_2 \in \mathrm{faceClosure}(\mathcal{F}_2)$. -/
@[expose]
def IsGenericShift (F₁ F₂ : _root_.WeightedConeComplex n) (v : Fin n → ℝ) : Prop :=
  ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
    Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
      v ∉ τ₁.coneSpan ⊔ τ₂.coneSpan

/-- Definitional unfolding of `PaperLib.WeightedConeComplex.IsGenericShift`. -/
lemma isGenericShift_def (F₁ F₂ : _root_.WeightedConeComplex n) (v : Fin n → ℝ) :
    IsGenericShift F₁ F₂ v =
      (∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
        Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
          v ∉ τ₁.coneSpan ⊔ τ₂.coneSpan) := rfl

/-- Characterization of `PaperLib.WeightedConeComplex.IsGenericShift`. -/
@[grind =] lemma isGenericShift_iff {F₁ F₂ : _root_.WeightedConeComplex n} {v : Fin n → ℝ} :
    IsGenericShift F₁ F₂ v ↔
      ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
        Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
          v ∉ τ₁.coneSpan ⊔ τ₂.coneSpan := Iff.rfl

private lemma finite_faceClosure_of_isRationalCone {F : _root_.WeightedConeComplex n}
    (hrat : ∀ C ∈ F.cones, C.IsRationalCone) : F.faceClosure.Finite := by
  have h_eq : F.faceClosure = ⋃ σ ∈ (F.cones : Set (_root_.PointedCone ℝ (Fin n → ℝ))),
      {τ : _root_.PointedCone ℝ (Fin n → ℝ) | τ.IsFaceOf σ} := by
    ext τ
    simp only [mem_faceClosure_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq, exists_prop]
  rw [h_eq]
  refine F.cones.finite_toSet.biUnion fun σ hσ ↦ ?_
  have : Finite σ.Face := _root_.PointedCone.FG.finite_face (hrat σ hσ).fg
  have hrange : {τ : _root_.PointedCone ℝ (Fin n → ℝ) | τ.IsFaceOf σ} =
      Set.range fun E : σ.Face ↦ E.toPointedCone := by
    ext τ; exact ⟨fun h ↦ ⟨⟨τ, h⟩, rfl⟩, fun ⟨E, hE⟩ ↦ hE ▸ E.isFaceOf⟩
  exact hrange ▸ Set.finite_range _

/-- Every pair of weighted cone complexes $\mathcal{F}_1, \mathcal{F}_2$ in $\mathbb{R}^n$ with
rational facets admits a generic shift $v \in \mathbb{R}^n$. -/
theorem exists_isGenericShift {F₁ F₂ : _root_.WeightedConeComplex n}
    (h₁ : ∀ C ∈ F₁.cones, C.IsRationalCone) (h₂ : ∀ C ∈ F₂.cones, C.IsRationalCone) :
    ∃ v : Fin n → ℝ, IsGenericShift F₁ F₂ v := by
  classical
  have hf₁ := finite_faceClosure_of_isRationalCone h₁
  have hf₂ := finite_faceClosure_of_isRationalCone h₂
  let Walls : Finset (Submodule ℝ (Fin n → ℝ)) :=
    ((hf₁.toFinset ×ˢ hf₂.toFinset).image fun p ↦ p.1.coneSpan ⊔ p.2.coneSpan).filter
      fun H ↦ Module.finrank ℝ H < n
  have hW : ∀ H ∈ Walls, ¬ ((⊤ : Submodule ℝ (Fin n → ℝ)) ≤ H) := fun H hH hle ↦ by
    have hlt := (Finset.mem_filter.mp hH).2
    have hfr := Submodule.finrank_mono hle
    rw [finrank_top, Module.finrank_fin_fun] at hfr
    omega
  obtain ⟨v, -, hv⟩ := Submodule.exists_mem_and_forall_notMem Walls hW
  refine ⟨v, fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ hv _ ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(τ₁, τ₂),
    Finset.mem_product.mpr ⟨hf₁.mem_toFinset.mpr hτ₁, hf₂.mem_toFinset.mpr hτ₂⟩, rfl⟩, hlt⟩

/-- Under a generic shift $v$, any intersecting facet pair $(C_1, C_2) \in \Sigma(\mathcal{F}_1)
\times \Sigma(\mathcal{F}_2)$ with $C_1 \cap (v + C_2) \ne \emptyset$ has full linear span
$\mathrm{span}_{\mathbb{R}}(C_1) \sqcup \mathrm{span}_{\mathbb{R}}(C_2) = \top$. -/
theorem IsGenericShift.coneSpan_sup_eq_top_of_inter_nonempty
    {F₁ F₂ : _root_.WeightedConeComplex n} {v : Fin n → ℝ} (hv : IsGenericShift F₁ F₂ v)
    {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)} (h₁ : C₁ ∈ F₁.cones) (h₂ : C₂ ∈ F₂.cones)
    (hne : ((C₁ : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (C₂ : Set (Fin n → ℝ)))).Nonempty) :
    (C₁.coneSpan ⊔ C₂.coneSpan : Submodule ℝ (Fin n → ℝ)) = ⊤ := by
  rcases hne with ⟨x₁, hx₁, x₂, hx₂, hx₂_eq⟩
  have hv_eq : v = x₁ - x₂ := by dsimp only at hx₂_eq; rw [← hx₂_eq]; abel
  have hv_mem : v ∈ C₁.coneSpan ⊔ C₂.coneSpan := by
    rw [hv_eq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (C₁.subset_coneSpan hx₁))
      (Submodule.mem_sup_right (C₂.subset_coneSpan hx₂))
  have hnot_lt : ¬ Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) < n := fun hlt ↦
    hv C₁ (mem_faceClosure_iff.mpr ⟨C₁, h₁, _root_.PointedCone.IsFaceOf.refl C₁⟩)
      C₂ (mem_faceClosure_iff.mpr ⟨C₂, h₂, _root_.PointedCone.IsFaceOf.refl C₂⟩) hlt hv_mem
  have hle : Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) ≤ n :=
    (Submodule.finrank_le _).trans (by simp)
  exact Submodule.eq_top_of_finrank_eq ((by omega : Module.finrank ℝ ↥(C₁.coneSpan ⊔ C₂.coneSpan) =
    n).trans (Module.finrank_fin_fun ℝ).symm)

/-- **Fulton–Sturmfels Tropical Stable Intersection** $\mathcal{F}_1 \cap_{\mathrm{st}}^v
\mathcal{F}_2$ of two weighted cone complexes in $\mathbb{R}^n$ at a shift vector
$v \in \mathbb{R}^n$: facets are $C_1 \sqcap C_2$ over stable cone pairs $(C_1, C_2) \in
\Sigma(\mathcal{F}_1) \times \Sigma(\mathcal{F}_2)$ meeting under the shift $v$
($C_1 \cap (C_2 + v) \ne \emptyset$, equivalently $v \in C_1 - C_2$), with weights summing
$w_{\mathcal{F}_1}(C_1)\, w_{\mathcal{F}_2}(C_2)\, [\mathbb{Z}^n : N_{C_1} + N_{C_2}]$. -/
noncomputable def stableInter (F₁ F₂ : _root_.WeightedConeComplex n) (v : Fin n → ℝ) :
    _root_.WeightedConeComplex n where
  cones := by
    classical
    exact ((F₁.cones ×ˢ F₂.cones).filter fun p ↦
      PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
        ((p.1 : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin n → ℝ)))).Nonempty).image
      fun p ↦ p.1 ⊓ p.2
  weight C := by
    classical
    exact ∑ p ∈ (F₁.cones ×ˢ F₂.cones).filter (fun p ↦
        PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
          ((p.1 : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin n → ℝ)))).Nonempty ∧
          p.1 ⊓ p.2 = C),
      F₁.weight p.1 * F₂.weight p.2 * PaperLib.PointedCone.coneLatticeIndex p.1 p.2

/-- Membership characterization for the cones of `PaperLib.WeightedConeComplex.stableInter`. -/
@[grind =] lemma mem_cones_stableInter_iff {F₁ F₂ : _root_.WeightedConeComplex n}
    {v : Fin n → ℝ} {C : _root_.PointedCone ℝ (Fin n → ℝ)} :
    C ∈ (stableInter F₁ F₂ v).cones ↔
      ∃ C₁ ∈ F₁.cones, ∃ C₂ ∈ F₂.cones,
        PaperLib.PointedCone.IsStableConePair C₁ C₂ ∧
          ((C₁ : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (C₂ : Set (Fin n → ℝ)))).Nonempty ∧
          C₁ ⊓ C₂ = C := by
  classical
  simp only [stableInter, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨C₁, C₂, ⟨⟨h₁, h₂⟩, hst, hne⟩, heq⟩ ↦ ⟨C₁, h₁, C₂, h₂, hst, hne, heq⟩,
    fun ⟨C₁, h₁, C₂, h₂, hst, hne, heq⟩ ↦ ⟨C₁, C₂, ⟨⟨h₁, h₂⟩, hst, hne⟩, heq⟩⟩

/-- Explicit finite-sum weight formula for `PaperLib.WeightedConeComplex.stableInter`. -/
lemma weight_stableInter_eq
    (F₁ F₂ : _root_.WeightedConeComplex n) (v : Fin n → ℝ)
    (C : _root_.PointedCone ℝ (Fin n → ℝ))
    [DecidablePred fun p : _root_.PointedCone ℝ (Fin n → ℝ) ×
        _root_.PointedCone ℝ (Fin n → ℝ) ↦
      PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
        ((p.1 : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin n → ℝ)))).Nonempty ∧
        p.1 ⊓ p.2 = C] :
    (stableInter F₁ F₂ v).weight C =
      ∑ p ∈ (F₁.cones ×ˢ F₂.cones).filter (fun p ↦
          PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
            ((p.1 : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin n → ℝ)))).Nonempty ∧
            p.1 ⊓ p.2 = C),
        F₁.weight p.1 * F₂.weight p.2 * PaperLib.PointedCone.coneLatticeIndex p.1 p.2 := by
  dsimp only [stableInter]
  congr 1
  ext p
  simp

/-- Equivalence between shifted cone intersection $C_1 \cap (C_2 + v) \ne \emptyset$ and
existence of $x \in C_1$ with $x - v \in C_2$. -/
lemma nonempty_inter_shift_iff_exists_sub {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℝ} :
    ((C₁ : Set (Fin n → ℝ)) ∩
        ((fun x ↦ v + x) '' (C₂ : Set (Fin n → ℝ)))).Nonempty ↔
      ∃ x ∈ C₁, x - v ∈ C₂ := by
  refine ⟨fun ⟨x, hx₁, x₂, hx₂, hx₂_eq⟩ ↦ ⟨x, hx₁, ?_⟩,
    fun ⟨x, hx₁, hx₂⟩ ↦ ⟨x, hx₁, x - v, hx₂, ?_⟩⟩
  · dsimp only at hx₂_eq; rwa [show x - v = x₂ by rw [← hx₂_eq]; abel]
  · dsimp only; abel

/-- Equivalence between shifted cone intersection $C_1 \cap (C_2 + v) \ne \emptyset$ and
$v \in C_1 - C_2$. -/
lemma nonempty_inter_shift_iff_mem_sub {C₁ C₂ : _root_.PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℝ} :
    ((C₁ : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (C₂ : Set (Fin n → ℝ)))).Nonempty ↔
      v ∈ (C₁ : Set (Fin n → ℝ)) - (C₂ : Set (Fin n → ℝ)) := by
  rw [nonempty_inter_shift_iff_exists_sub, Set.mem_sub]
  refine ⟨fun ⟨x, hx₁, hx₂⟩ ↦ ⟨x, hx₁, x - v, hx₂, by abel⟩,
    fun ⟨x, hx₁, y, hx₂, hxy⟩ ↦ ⟨x, hx₁, ?_⟩⟩
  rwa [show x - v = y by rw [← hxy]; abel]

/-- Support of `stableInter F₁ F₂ v` is contained in `F₁.support ∩ F₂.support`. -/
theorem support_stableInter_subset_inter (F₁ F₂ : _root_.WeightedConeComplex n) (v : Fin n → ℝ) :
    (stableInter F₁ F₂ v).support ⊆ F₁.support ∩ F₂.support := by
  intro x hx
  rcases mem_support_iff.mp hx with ⟨_, hC, hxC⟩
  rcases mem_cones_stableInter_iff.mp hC with ⟨C₁, h₁, C₂, h₂, -, -, rfl⟩
  exact ⟨mem_support_iff.mpr ⟨C₁, h₁, hxC.1⟩, mem_support_iff.mpr ⟨C₂, h₂, hxC.2⟩⟩

/-- Every facet of `stableInter F₁ F₂ v` is rational whenever all facets of `F₁` and `F₂` are
rational. -/
theorem isRationalCone_of_mem_cones_stableInter {F₁ F₂ : _root_.WeightedConeComplex n}
    (h₁ : ∀ C ∈ F₁.cones, C.IsRationalCone) (h₂ : ∀ C ∈ F₂.cones, C.IsRationalCone)
    {v : Fin n → ℝ} {C : _root_.PointedCone ℝ (Fin n → ℝ)}
    (hC : C ∈ (stableInter F₁ F₂ v).cones) :
    C.IsRationalCone := by
  rcases mem_cones_stableInter_iff.mp hC with ⟨C₁, hC₁, C₂, hC₂, -, -, rfl⟩
  exact PaperLib.PointedCone.IsRationalCone.inf (h₁ C₁ hC₁) (h₂ C₂ hC₂)

/-- If $\mathcal{F}_1, \mathcal{F}_2$ have rational facets of positive weight, every facet of
$\mathcal{F}_1 \cap_{\mathrm{st}}^v \mathcal{F}_2$ has strictly positive weight. -/
theorem weight_pos_of_mem_cones_stableInter {F₁ F₂ : _root_.WeightedConeComplex n}
    (h₁ : ∀ C ∈ F₁.cones, C.IsRationalCone ∧ 0 < F₁.weight C)
    (h₂ : ∀ C ∈ F₂.cones, C.IsRationalCone ∧ 0 < F₂.weight C)
    {v : Fin n → ℝ} {C : _root_.PointedCone ℝ (Fin n → ℝ)}
    (hC : C ∈ (stableInter F₁ F₂ v).cones) :
    0 < (stableInter F₁ F₂ v).weight C := by
  classical
  rcases mem_cones_stableInter_iff.mp hC with ⟨C₁, hC₁, C₂, hC₂, hst, hne, h_eq⟩
  rw [weight_stableInter_eq]
  have hmem : (C₁, C₂) ∈ (F₁.cones ×ˢ F₂.cones).filter
      (fun p ↦ PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
        ((p.1 : Set (Fin n → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin n → ℝ)))).Nonempty ∧
        p.1 ⊓ p.2 = C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC₁, hC₂⟩, hst, hne, h_eq⟩
  have hterm : 0 < F₁.weight C₁ * F₂.weight C₂ * PaperLib.PointedCone.coneLatticeIndex C₁ C₂ :=
    Nat.mul_pos (Nat.mul_pos (h₁ C₁ hC₁).2 (h₂ C₂ hC₂).2)
      (hst.coneLatticeIndex_pos (h₁ C₁ hC₁).1 (h₂ C₂ hC₂).1)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun p : _root_.PointedCone ℝ (Fin n → ℝ) × _root_.PointedCone ℝ (Fin n → ℝ) ↦
      F₁.weight p.1 * F₂.weight p.2 * PaperLib.PointedCone.coneLatticeIndex p.1 p.2)
    (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma coneDim_eq_of_mem_cones_stableInter {F₁ F₂ : _root_.WeightedConeComplex n}
    (h₁ : F₁.IsPureComplex) (h₂ : F₂.IsPureComplex)
    {v : Fin n → ℝ} {C : _root_.PointedCone ℝ (Fin n → ℝ)}
    (hC : C ∈ (stableInter F₁ F₂ v).cones) :
    C.coneDim = n - (F₁.complexCodim + F₂.complexCodim) ∧
      C.coneCodim = F₁.complexCodim + F₂.complexCodim := by
  rcases mem_cones_stableInter_iff.mp hC with ⟨C₁, hC₁, C₂, hC₂, hst, -, rfl⟩
  have hcod₁ : C₁.coneCodim = F₁.complexCodim := by
    rw [_root_.PointedCone.coneCodim_def, h₁ C₁ hC₁, complexCodim_def]
  have hcod₂ : C₂.coneCodim = F₂.complexCodim := by
    rw [_root_.PointedCone.coneCodim_def, h₂ C₂ hC₂, complexCodim_def]
  have hcod : (C₁ ⊓ C₂).coneCodim = F₁.complexCodim + F₂.complexCodim := by
    rw [hst.coneCodim_inf, hcod₁, hcod₂]
  exact ⟨by rw [← (C₁ ⊓ C₂).sub_coneCodim_eq_coneDim, hcod], hcod⟩

/-- If $\mathcal{F}_1, \mathcal{F}_2$ are pure cone complexes, then
$\mathcal{F}_1 \cap_{\mathrm{st}}^v \mathcal{F}_2$ is pure. -/
theorem isPureComplex_stableInter {F₁ F₂ : _root_.WeightedConeComplex n}
    (h₁ : F₁.IsPureComplex) (h₂ : F₂.IsPureComplex) (v : Fin n → ℝ) :
    (stableInter F₁ F₂ v).IsPureComplex := by
  intro C hC
  have hdimC := (coneDim_eq_of_mem_cones_stableInter h₁ h₂ hC).1
  rw [hdimC, complexDim_def]
  refine le_antisymm
    (by have h := Finset.le_sup (f := _root_.PointedCone.coneDim) hC; rwa [hdimC] at h) ?_
  refine Finset.sup_le fun D hD ↦ ?_
  rw [(coneDim_eq_of_mem_cones_stableInter h₁ h₂ hD).1]

/-- If $\mathcal{F}_1, \mathcal{F}_2$ are pure and $\Sigma(\mathcal{F}_1 \cap_{\mathrm{st}}^v
\mathcal{F}_2)$ is nonempty, then $\mathrm{codim}(\mathcal{F}_1 \cap_{\mathrm{st}}^v \mathcal{F}_2)
= \mathrm{codim}(\mathcal{F}_1) + \mathrm{codim}(\mathcal{F}_2)$. -/
theorem complexCodim_stableInter {F₁ F₂ : _root_.WeightedConeComplex n}
    (h₁ : F₁.IsPureComplex) (h₂ : F₂.IsPureComplex) {v : Fin n → ℝ}
    (hnon : (stableInter F₁ F₂ v).cones.Nonempty) :
    (stableInter F₁ F₂ v).complexCodim = F₁.complexCodim + F₂.complexCodim := by
  rcases hnon with ⟨C, hC⟩
  have hpure := isPureComplex_stableInter h₁ h₂ v C hC
  have hcod := (coneDim_eq_of_mem_cones_stableInter h₁ h₂ hC).2
  rw [complexCodim_def, ← hpure, ← _root_.PointedCone.coneCodim_def, hcod]

section StandardTropLineSelfInter

private lemma mem_intRay_neg_e0_iff {x : Fin 2 → ℝ} :
    x ∈ _root_.PointedCone.intRay (![-1, 0] : Fin 2 → ℤ) ↔ x 0 ≤ 0 ∧ x 1 = 0 := by
  rw [_root_.PointedCone.intRay_def, _root_.PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 0, by linarith, by ext i; fin_cases i <;> simp [hx1]⟩⟩

private lemma mem_intRay_neg_e1_iff {x : Fin 2 → ℝ} :
    x ∈ _root_.PointedCone.intRay (![0, -1] : Fin 2 → ℤ) ↔ x 0 = 0 ∧ x 1 ≤ 0 := by
  rw [_root_.PointedCone.intRay_def, _root_.PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 1, by linarith, by ext i; fin_cases i <;> simp [hx0]⟩⟩

private lemma mem_intRay_diag_iff {x : Fin 2 → ℝ} :
    x ∈ _root_.PointedCone.intRay (![1, 1] : Fin 2 → ℤ) ↔ 0 ≤ x 0 ∧ x 0 = x 1 := by
  rw [_root_.PointedCone.intRay_def, _root_.PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx01⟩ ↦ ⟨x 0, hx0, by ext i; fin_cases i <;> simp [hx01]⟩⟩

private lemma isStableConePair_tropRays {w₁ w₂ : Fin 2 → ℤ} {i₁ i₂ : Fin 2}
    (hw₁ : w₁ i₁ = 1 ∨ w₁ i₁ = -1) (hw₂ : w₂ i₂ = 1 ∨ w₂ i₂ = -1)
    (hinf : _root_.PointedCone.intRay w₁ ⊓ _root_.PointedCone.intRay w₂ = ⊥)
    (hspan : (_root_.PointedCone.intRay w₁).coneSpan ⊔
        (_root_.PointedCone.intRay w₂).coneSpan = ⊤) :
    PaperLib.PointedCone.IsStableConePair
      (_root_.PointedCone.intRay w₁) (_root_.PointedCone.intRay w₂) := by
  have hd₁ : (_root_.PointedCone.intRay w₁).coneDim = 1 := by
    have h := (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay hw₁).coneDim_add_one
    simpa using h.symm
  have hd₂ : (_root_.PointedCone.intRay w₂).coneDim = 1 := by
    have h := (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay hw₂).coneDim_add_one
    simpa using h.symm
  refine ⟨?_, ?_⟩
  · rw [hspan, finrank_top, Module.finrank_fin_fun]
  · rw [hinf, _root_.PointedCone.coneDim_bot, hd₁, hd₂]

private lemma coneLatticeIndex_eq_one_of_intBasis {C₁ C₂ : _root_.PointedCone ℝ (Fin 2 → ℝ)}
    {v₁ v₂ : Fin 2 → ℤ} (hv₁ : v₁ ∈ C₁.coneLattice) (hv₂ : v₂ ∈ C₂.coneLattice)
    (hgen : ∀ u : Fin 2 → ℤ, ∃ a b : ℤ, u = a • v₁ + b • v₂) :
    PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1 := by
  rw [PaperLib.PointedCone.coneLatticeIndex_def, AddSubgroup.index_eq_one, eq_top_iff]
  intro u _
  rcases hgen u with ⟨a, b, rfl⟩
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ hv₁ a))
    (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ hv₂ b))

/-- Characterization of generic shifts for self-intersection of `standardTropLineFan2D`:
$v \in \mathbb{R}^2$ is generic iff $v_0 \ne 0$, $v_1 \ne 0$, and $v_0 \ne v_1$. -/
theorem isGenericShift_standardTropLineFan2D_iff {v : Fin 2 → ℝ} :
    IsGenericShift standardTropLineFan2D standardTropLineFan2D v ↔
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 0 ≠ v 1 := by
  let r0 := _root_.PointedCone.intRay (![-1, 0] : Fin 2 → ℤ)
  let r1 := _root_.PointedCone.intRay (![0, -1] : Fin 2 → ℤ)
  let r2 := _root_.PointedCone.intRay (![1, 1] : Fin 2 → ℤ)
  have hr0_mem : r0 ∈ standardTropLineFan2D.faceClosure :=
    mem_faceClosure_iff.mpr
      ⟨r0, mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl), _root_.PointedCone.IsFaceOf.refl _⟩
  have hr1_mem : r1 ∈ standardTropLineFan2D.faceClosure :=
    mem_faceClosure_iff.mpr
      ⟨r1, mem_cones_standardTropLineFan2D_iff.mpr (Or.inr (Or.inl rfl)),
        _root_.PointedCone.IsFaceOf.refl _⟩
  have hr2_mem : r2 ∈ standardTropLineFan2D.faceClosure :=
    mem_faceClosure_iff.mpr
      ⟨r2, mem_cones_standardTropLineFan2D_iff.mpr (Or.inr (Or.inr rfl)),
        _root_.PointedCone.IsFaceOf.refl _⟩
  have hbot_mem : (⊥ : _root_.PointedCone ℝ (Fin 2 → ℝ)) ∈ standardTropLineFan2D.faceClosure :=
    mem_faceClosure_iff.mpr
      ⟨r0, mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl),
        (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay (i₀ := 0) (Or.inr rfl)).isFaceOf⟩
  have hd0 : r0.coneDim = 1 := by
    have h := (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay
      (n := 2) (v := ![-1, 0]) (i₀ := 0) (Or.inr rfl)).coneDim_add_one
    simpa using h.symm
  have hd1 : r1.coneDim = 1 := by
    have h := (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay
      (n := 2) (v := ![0, -1]) (i₀ := 1) (Or.inr rfl)).coneDim_add_one
    simpa using h.symm
  have hd2 : r2.coneDim = 1 := by
    have h := (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay
      (n := 2) (v := ![1, 1]) (i₀ := 0) (Or.inl rfl)).coneDim_add_one
    simpa using h.symm
  have hspan0 :
      r0.coneSpan = Submodule.span ℝ ({(![-1, 0] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    dsimp only [r0]
    rw [_root_.PointedCone.coneSpan_def, _root_.PointedCone.intRay_def,
      Submodule.span_span_of_tower]
    congr 2; ext i; fin_cases i <;> simp
  have hspan1 :
      r1.coneSpan = Submodule.span ℝ ({(![0, -1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    dsimp only [r1]
    rw [_root_.PointedCone.coneSpan_def, _root_.PointedCone.intRay_def,
      Submodule.span_span_of_tower]
    congr 2; ext i; fin_cases i <;> simp
  have hspan2 :
      r2.coneSpan = Submodule.span ℝ ({(![1, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    dsimp only [r2]
    rw [_root_.PointedCone.coneSpan_def, _root_.PointedCone.intRay_def,
      Submodule.span_span_of_tower]
    congr 2; ext i; fin_cases i <;> simp
  have hmem_sp0 : ∀ x : Fin 2 → ℝ, x ∈ r0.coneSpan ↔ x 1 = 0 := fun x ↦ by
    rw [hspan0, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun hx ↦ ⟨-x 0, by ext i; fin_cases i <;> simp [hx]⟩⟩
  have hmem_sp1 : ∀ x : Fin 2 → ℝ, x ∈ r1.coneSpan ↔ x 0 = 0 := fun x ↦ by
    rw [hspan1, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun hx ↦ ⟨-x 1, by ext i; fin_cases i <;> simp [hx]⟩⟩
  have hmem_sp2 : ∀ x : Fin 2 → ℝ, x ∈ r2.coneSpan ↔ x 0 = x 1 := fun x ↦ by
    rw [hspan2, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun hx ↦ ⟨x 0, by ext i; fin_cases i <;> simp [hx]⟩⟩
  constructor
  · intro hv
    have hnot0 : v ∉ r0.coneSpan := by
      have := hv r0 hr0_mem ⊥ hbot_mem (by rw [_root_.PointedCone.coneSpan_bot, sup_bot_eq,
        ← _root_.PointedCone.coneDim_def, hd0]; decide)
      simpa [_root_.PointedCone.coneSpan_bot] using this
    have hnot1 : v ∉ r1.coneSpan := by
      have := hv r1 hr1_mem ⊥ hbot_mem (by rw [_root_.PointedCone.coneSpan_bot, sup_bot_eq,
        ← _root_.PointedCone.coneDim_def, hd1]; decide)
      simpa [_root_.PointedCone.coneSpan_bot] using this
    have hnot2 : v ∉ r2.coneSpan := by
      have := hv r2 hr2_mem ⊥ hbot_mem (by rw [_root_.PointedCone.coneSpan_bot, sup_bot_eq,
        ← _root_.PointedCone.coneDim_def, hd2]; decide)
      simpa [_root_.PointedCone.coneSpan_bot] using this
    exact ⟨mt (hmem_sp1 v).mpr hnot1, mt (hmem_sp0 v).mpr hnot0, mt (hmem_sp2 v).mpr hnot2⟩
  · rintro ⟨hv0, hv1, hv01⟩ τ₁ hτ₁ τ₂ hτ₂ hlt hv_mem
    have hfc_cases : ∀ τ ∈ standardTropLineFan2D.faceClosure,
        τ = ⊥ ∨ τ = r0 ∨ τ = r1 ∨ τ = r2 := fun τ hτ ↦ by
      rcases mem_faceClosure_iff.mp hτ with ⟨σ, hσ, hface⟩
      have hle_dim : τ.coneDim ≤ 1 := by
        have hm := Submodule.finrank_mono (_root_.PointedCone.coneSpan_mono hface.le)
        rw [← _root_.PointedCone.coneDim_def, ← _root_.PointedCone.coneDim_def] at hm
        rcases mem_cones_standardTropLineFan2D_iff.mp hσ with rfl | rfl | rfl
        · exact hm.trans hd0.le
        · exact hm.trans hd1.le
        · exact hm.trans hd2.le
      rcases Nat.eq_or_lt_of_le hle_dim with h1 | h0
      · have hspan_eq : ∀ {σ₀ : _root_.PointedCone ℝ (Fin 2 → ℝ)},
            σ₀.coneDim = 1 → τ.IsFaceOf σ₀ → τ = σ₀ := by
          intro σ₀ hσ₀dim hf
          have hsp : τ.coneSpan = σ₀.coneSpan := Submodule.eq_of_le_of_finrank_eq
            (_root_.PointedCone.coneSpan_mono hf.le)
            (by rw [← _root_.PointedCone.coneDim_def, ← _root_.PointedCone.coneDim_def, h1, hσ₀dim])
          ext x
          exact ⟨fun hx ↦ hf.le hx, fun hx ↦ hf.mem_of_mem_coneSpan hx
            (hsp.symm ▸ σ₀.subset_coneSpan hx)⟩
        rcases mem_cones_standardTropLineFan2D_iff.mp hσ with rfl | rfl | rfl
        · exact Or.inr (Or.inl (hspan_eq hd0 hface))
        · exact Or.inr (Or.inr (Or.inl (hspan_eq hd1 hface)))
        · exact Or.inr (Or.inr (Or.inr (hspan_eq hd2 hface)))
      · exact Or.inl (_root_.PointedCone.eq_bot_of_coneDim_eq_zero (by omega))
    have hsup_top : ∀ {a b : _root_.PointedCone ℝ (Fin 2 → ℝ)},
        (∀ x : Fin 2 → ℝ, ∃ c d : Fin 2 → ℝ, c ∈ a.coneSpan ∧ d ∈ b.coneSpan ∧ c + d = x) →
        Module.finrank ℝ ↥(a.coneSpan ⊔ b.coneSpan) < 2 → False := by
      intro a b hcov hlt_ab
      have htop : (a.coneSpan ⊔ b.coneSpan : Submodule ℝ (Fin 2 → ℝ)) = ⊤ :=
        top_unique fun x _ ↦ let ⟨c, d, hc, hd, hcd⟩ := hcov x; hcd ▸ Submodule.add_mem _
          (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)
      rw [htop, finrank_top, Module.finrank_fin_fun] at hlt_ab
      omega
    rcases hfc_cases τ₁ hτ₁ with rfl | rfl | rfl | rfl <;>
      rcases hfc_cases τ₂ hτ₂ with rfl | rfl | rfl | rfl
    · simp only [_root_.PointedCone.coneSpan_bot, sup_idem, Submodule.mem_bot] at hv_mem
      exact hv0 (by simp [hv_mem])
    · simp only [_root_.PointedCone.coneSpan_bot, bot_sup_eq] at hv_mem
      exact hv1 ((hmem_sp0 v).mp hv_mem)
    · simp only [_root_.PointedCone.coneSpan_bot, bot_sup_eq] at hv_mem
      exact hv0 ((hmem_sp1 v).mp hv_mem)
    · simp only [_root_.PointedCone.coneSpan_bot, bot_sup_eq] at hv_mem
      exact hv01 ((hmem_sp2 v).mp hv_mem)
    · simp only [_root_.PointedCone.coneSpan_bot, sup_bot_eq] at hv_mem
      exact hv1 ((hmem_sp0 v).mp hv_mem)
    · simp only [sup_idem] at hv_mem
      exact hv1 ((hmem_sp0 v).mp hv_mem)
    · exact hsup_top (fun x ↦ ⟨![x 0, 0], ![0, x 1],
        (hmem_sp0 _).mpr rfl, (hmem_sp1 _).mpr rfl, by ext i; fin_cases i <;> simp⟩) hlt
    · exact hsup_top (fun x ↦ ⟨![x 0 - x 1, 0], ![x 1, x 1],
        (hmem_sp0 _).mpr rfl, (hmem_sp2 _).mpr rfl, by ext i; fin_cases i <;> simp⟩) hlt
    · simp only [_root_.PointedCone.coneSpan_bot, sup_bot_eq] at hv_mem
      exact hv0 ((hmem_sp1 v).mp hv_mem)
    · exact hsup_top (fun x ↦ ⟨![0, x 1], ![x 0, 0],
        (hmem_sp1 _).mpr rfl, (hmem_sp0 _).mpr rfl, by ext i; fin_cases i <;> simp⟩) hlt
    · simp only [sup_idem] at hv_mem
      exact hv0 ((hmem_sp1 v).mp hv_mem)
    · exact hsup_top (fun x ↦ ⟨![0, x 1 - x 0], ![x 0, x 0],
        (hmem_sp1 _).mpr rfl, (hmem_sp2 _).mpr rfl, by ext i; fin_cases i <;> simp⟩) hlt
    · simp only [_root_.PointedCone.coneSpan_bot, sup_bot_eq] at hv_mem
      exact hv01 ((hmem_sp2 v).mp hv_mem)
    · exact hsup_top (fun x ↦ ⟨![x 1, x 1], ![x 0 - x 1, 0],
        (hmem_sp2 _).mpr rfl, (hmem_sp0 _).mpr rfl, by ext i; fin_cases i <;> simp⟩) hlt
    · exact hsup_top (fun x ↦ ⟨![x 0, x 0], ![0, x 1 - x 0],
        (hmem_sp2 _).mpr rfl, (hmem_sp1 _).mpr rfl, by ext i; fin_cases i <;> simp⟩) hlt
    · simp only [sup_idem] at hv_mem
      exact hv01 ((hmem_sp2 v).mp hv_mem)

/-- Concrete generic shift vector `(2, 1)` for `standardTropLineFan2D` self-intersection. -/
theorem isGenericShift_standardTropLineFan2D_two_one :
    IsGenericShift standardTropLineFan2D standardTropLineFan2D ![2, 1] :=
  isGenericShift_standardTropLineFan2D_iff.mpr (by norm_num)

private lemma standardTropLineFan2D_pair_active_iff {v : Fin 2 → ℝ}
    (hv : IsGenericShift standardTropLineFan2D standardTropLineFan2D v) :
    (∀ C₁ C₂ : _root_.PointedCone ℝ (Fin 2 → ℝ),
      C₁ ∈ standardTropLineFan2D.cones → C₂ ∈ standardTropLineFan2D.cones →
      PaperLib.PointedCone.IsStableConePair C₁ C₂ →
      ((C₁ : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (C₂ : Set (Fin 2 → ℝ)))).Nonempty →
      C₁ ⊓ C₂ = ⊥) ∧
    (∃ p : _root_.PointedCone ℝ (Fin 2 → ℝ) × _root_.PointedCone ℝ (Fin 2 → ℝ),
      p.1 ∈ standardTropLineFan2D.cones ∧ p.2 ∈ standardTropLineFan2D.cones ∧
        PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
        ((p.1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin 2 → ℝ)))).Nonempty ∧
        p.1 ⊓ p.2 = ⊥ ∧
        PaperLib.PointedCone.coneLatticeIndex p.1 p.2 = 1 ∧
        ∀ q : _root_.PointedCone ℝ (Fin 2 → ℝ) × _root_.PointedCone ℝ (Fin 2 → ℝ),
          q.1 ∈ standardTropLineFan2D.cones → q.2 ∈ standardTropLineFan2D.cones →
          PaperLib.PointedCone.IsStableConePair q.1 q.2 →
          ((q.1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (q.2 : Set (Fin 2 → ℝ)))).Nonempty →
          q = p) := by
  rcases isGenericShift_standardTropLineFan2D_iff.mp hv with ⟨hv0, hv1, hv01⟩
  let r0 := _root_.PointedCone.intRay (![-1, 0] : Fin 2 → ℤ)
  let r1 := _root_.PointedCone.intRay (![0, -1] : Fin 2 → ℤ)
  let r2 := _root_.PointedCone.intRay (![1, 1] : Fin 2 → ℤ)
  have hr0 : r0 ∈ standardTropLineFan2D.cones :=
    mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl)
  have hr1 : r1 ∈ standardTropLineFan2D.cones :=
    mem_cones_standardTropLineFan2D_iff.mpr (Or.inr (Or.inl rfl))
  have hr2 : r2 ∈ standardTropLineFan2D.cones :=
    mem_cones_standardTropLineFan2D_iff.mpr (Or.inr (Or.inr rfl))
  have hinf01 : r0 ⊓ r1 = ⊥ := _root_.le_bot_iff.mp fun x ⟨hx, hy⟩ ↦
    (Submodule.mem_bot _).mpr <| by
      ext i; fin_cases i
      · exact (mem_intRay_neg_e1_iff.mp hy).1
      · exact (mem_intRay_neg_e0_iff.mp hx).2
  have hinf02 : r0 ⊓ r2 = ⊥ := _root_.le_bot_iff.mp fun x ⟨hx, hy⟩ ↦
    (Submodule.mem_bot _).mpr <| by
      have hx' := mem_intRay_neg_e0_iff.mp hx; have hy' := mem_intRay_diag_iff.mp hy
      ext i; fin_cases i <;> dsimp <;> linarith
  have hinf12 : r1 ⊓ r2 = ⊥ := _root_.le_bot_iff.mp fun x ⟨hx, hy⟩ ↦
    (Submodule.mem_bot _).mpr <| by
      have hx' := mem_intRay_neg_e1_iff.mp hx; have hy' := mem_intRay_diag_iff.mp hy
      ext i; fin_cases i <;> dsimp <;> linarith
  have hsp_top : ∀ {a b : _root_.PointedCone ℝ (Fin 2 → ℝ)},
      (∀ x : Fin 2 → ℝ, ∃ c ∈ a.coneSpan, ∃ d ∈ b.coneSpan, c + d = x) →
      a.coneSpan ⊔ b.coneSpan = ⊤ := fun hcov ↦
    top_unique fun x _ ↦ let ⟨c, hc, d, hd, hcd⟩ := hcov x; hcd ▸ Submodule.add_mem _
      (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)
  have hmem_sp0 : (![-1, 0] : Fin 2 → ℝ) ∈ r0.coneSpan :=
    r0.subset_coneSpan (mem_intRay_neg_e0_iff.mpr ⟨by norm_num, rfl⟩)
  have hmem_sp1 : (![0, -1] : Fin 2 → ℝ) ∈ r1.coneSpan :=
    r1.subset_coneSpan (mem_intRay_neg_e1_iff.mpr ⟨rfl, by norm_num⟩)
  have hmem_sp2 : (![1, 1] : Fin 2 → ℝ) ∈ r2.coneSpan :=
    r2.subset_coneSpan (mem_intRay_diag_iff.mpr ⟨by norm_num, rfl⟩)
  have htop01 : r0.coneSpan ⊔ r1.coneSpan = ⊤ := hsp_top fun x ↦
    ⟨(-x 0) • ![-1, 0], r0.coneSpan.smul_mem _ hmem_sp0, (-x 1) • ![0, -1],
      r1.coneSpan.smul_mem _ hmem_sp1, by ext i; fin_cases i <;> simp⟩
  have htop02 : r0.coneSpan ⊔ r2.coneSpan = ⊤ := hsp_top fun x ↦
    ⟨(x 1 - x 0) • ![-1, 0], r0.coneSpan.smul_mem _ hmem_sp0, (x 1) • ![1, 1],
      r2.coneSpan.smul_mem _ hmem_sp2, by ext i; fin_cases i <;> simp⟩
  have htop12 : r1.coneSpan ⊔ r2.coneSpan = ⊤ := hsp_top fun x ↦
    ⟨(x 0 - x 1) • ![0, -1], r1.coneSpan.smul_mem _ hmem_sp1, (x 0) • ![1, 1],
      r2.coneSpan.smul_mem _ hmem_sp2, by ext i; fin_cases i <;> simp⟩
  have hst01 : PaperLib.PointedCone.IsStableConePair r0 r1 :=
    isStableConePair_tropRays (i₁ := 0) (i₂ := 1) (Or.inr rfl) (Or.inr rfl) hinf01 htop01
  have hst02 : PaperLib.PointedCone.IsStableConePair r0 r2 :=
    isStableConePair_tropRays (i₁ := 0) (i₂ := 0) (Or.inr rfl) (Or.inl rfl) hinf02 htop02
  have hst12 : PaperLib.PointedCone.IsStableConePair r1 r2 :=
    isStableConePair_tropRays (i₁ := 1) (i₂ := 0) (Or.inr rfl) (Or.inl rfl) hinf12 htop12
  have hL0 : (![-1, 0] : Fin 2 → ℤ) ∈ r0.coneLattice :=
    _root_.PointedCone.mem_coneLattice_iff.mpr <| by
      have : intVecToReal (![-1, 0] : Fin 2 → ℤ) = ![-1, 0] := by ext i; fin_cases i <;> simp
      simpa [this] using hmem_sp0
  have hL1 : (![0, -1] : Fin 2 → ℤ) ∈ r1.coneLattice :=
    _root_.PointedCone.mem_coneLattice_iff.mpr <| by
      have : intVecToReal (![0, -1] : Fin 2 → ℤ) = ![0, -1] := by ext i; fin_cases i <;> simp
      simpa [this] using hmem_sp1
  have hL2 : (![1, 1] : Fin 2 → ℤ) ∈ r2.coneLattice :=
    _root_.PointedCone.mem_coneLattice_iff.mpr <| by
      have : intVecToReal (![1, 1] : Fin 2 → ℤ) = ![1, 1] := by ext i; fin_cases i <;> simp
      simpa [this] using hmem_sp2
  have hidx01 : PaperLib.PointedCone.coneLatticeIndex r0 r1 = 1 :=
    coneLatticeIndex_eq_one_of_intBasis hL0 hL1 fun u ↦
      ⟨-u 0, -u 1, by ext i; fin_cases i <;> simp⟩
  have hidx02 : PaperLib.PointedCone.coneLatticeIndex r0 r2 = 1 :=
    coneLatticeIndex_eq_one_of_intBasis hL0 hL2 fun u ↦
      ⟨-u 0 + u 1, u 1, by ext i; fin_cases i <;> simp⟩
  have hidx12 : PaperLib.PointedCone.coneLatticeIndex r1 r2 = 1 :=
    coneLatticeIndex_eq_one_of_intBasis hL1 hL2 fun u ↦
      ⟨u 0 - u 1, u 0, by ext i; fin_cases i <;> simp⟩
  have hnot_self : ∀ {w : Fin 2 → ℤ} {i₀ : Fin 2}, (w i₀ = 1 ∨ w i₀ = -1) →
      ¬ PaperLib.PointedCone.IsStableConePair
          (_root_.PointedCone.intRay w) (_root_.PointedCone.intRay w) := fun hw h ↦ by
    have hd := (_root_.PointedCone.isOutwardRidgeGenerator_bot_intRay hw).coneDim_add_one
    have h1 := h.1
    rw [sup_idem, ← _root_.PointedCone.coneDim_def] at h1
    simp only [_root_.PointedCone.coneDim_bot] at hd
    omega
  have hinf_eq : ∀ C₁ C₂ : _root_.PointedCone ℝ (Fin 2 → ℝ),
      C₁ ∈ standardTropLineFan2D.cones → C₂ ∈ standardTropLineFan2D.cones →
      PaperLib.PointedCone.IsStableConePair C₁ C₂ → C₁ ⊓ C₂ = ⊥ := fun C₁ C₂ h₁ h₂ hst ↦ by
    rcases mem_cones_standardTropLineFan2D_iff.mp h₁ with rfl | rfl | rfl <;>
      rcases mem_cones_standardTropLineFan2D_iff.mp h₂ with rfl | rfl | rfl
    · exact absurd hst (hnot_self (i₀ := 0) (Or.inr rfl))
    · exact hinf01
    · exact hinf02
    · rw [inf_comm]; exact hinf01
    · exact absurd hst (hnot_self (i₀ := 1) (Or.inr rfl))
    · exact hinf12
    · rw [inf_comm]; exact hinf02
    · rw [inf_comm]; exact hinf12
    · exact absurd hst (hnot_self (i₀ := 0) (Or.inl rfl))
  refine ⟨fun C₁ C₂ h₁ h₂ hst _ ↦ hinf_eq C₁ C₂ h₁ h₂ hst, ?_⟩
  have hn01 : ¬ ((r0 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (r1 : Set (Fin 2 → ℝ)))).Nonempty ↔
      ¬ (v 0 ≤ 0 ∧ 0 ≤ v 1) := by
    rw [nonempty_inter_shift_iff_exists_sub]
    constructor
    · intro h ⟨h0, h1⟩; exact h ⟨![v 0, 0], mem_intRay_neg_e0_iff.mpr ⟨h0, rfl⟩,
        mem_intRay_neg_e1_iff.mpr ⟨by simp, by simp [h1]⟩⟩
    · intro h ⟨x, hx0, hx1⟩
      rcases mem_intRay_neg_e0_iff.mp hx0 with ⟨hx00, hx01⟩
      rcases mem_intRay_neg_e1_iff.mp hx1 with ⟨hx10, hx11⟩
      simp only [Pi.sub_apply] at hx10 hx11
      exact h ⟨by linarith, by linarith⟩
  have hn10 : ¬ ((r1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (r0 : Set (Fin 2 → ℝ)))).Nonempty ↔
      ¬ (0 ≤ v 0 ∧ v 1 ≤ 0) := by
    rw [nonempty_inter_shift_iff_exists_sub]
    constructor
    · intro h ⟨h0, h1⟩; exact h ⟨![0, v 1], mem_intRay_neg_e1_iff.mpr ⟨rfl, h1⟩,
        mem_intRay_neg_e0_iff.mpr ⟨by simp [h0], by simp⟩⟩
    · intro h ⟨x, hx1, hx0⟩
      rcases mem_intRay_neg_e1_iff.mp hx1 with ⟨hx10, hx11⟩
      rcases mem_intRay_neg_e0_iff.mp hx0 with ⟨hx00, hx01⟩
      simp only [Pi.sub_apply] at hx00 hx01
      exact h ⟨by linarith, by linarith⟩
  have hn02 : ¬ ((r0 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (r2 : Set (Fin 2 → ℝ)))).Nonempty ↔
      ¬ (v 0 ≤ v 1 ∧ v 1 ≤ 0) := by
    rw [nonempty_inter_shift_iff_exists_sub]
    constructor
    · intro h ⟨h01, h1⟩; exact h ⟨![v 0 - v 1, 0],
        mem_intRay_neg_e0_iff.mpr ⟨sub_nonpos.mpr h01, rfl⟩,
        mem_intRay_diag_iff.mpr ⟨by simp [h1], by simp⟩⟩
    · intro h ⟨x, hx0, hx2⟩
      rcases mem_intRay_neg_e0_iff.mp hx0 with ⟨hx00, hx01⟩
      rcases mem_intRay_diag_iff.mp hx2 with ⟨hx20, hx21⟩
      simp only [Pi.sub_apply] at hx20 hx21
      exact h ⟨by linarith, by linarith⟩
  have hn20 : ¬ ((r2 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (r0 : Set (Fin 2 → ℝ)))).Nonempty ↔
      ¬ (0 ≤ v 1 ∧ v 1 ≤ v 0) := by
    rw [nonempty_inter_shift_iff_exists_sub]
    constructor
    · intro h ⟨h1, h10⟩; exact h ⟨![v 1, v 1], mem_intRay_diag_iff.mpr ⟨h1, rfl⟩,
        mem_intRay_neg_e0_iff.mpr ⟨sub_nonpos.mpr h10, sub_self _⟩⟩
    · intro h ⟨x, hx2, hx0⟩
      rcases mem_intRay_diag_iff.mp hx2 with ⟨hx20, hx21⟩
      rcases mem_intRay_neg_e0_iff.mp hx0 with ⟨hx00, hx01⟩
      simp only [Pi.sub_apply] at hx00 hx01
      exact h ⟨by linarith, by linarith⟩
  have hn12 : ¬ ((r1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (r2 : Set (Fin 2 → ℝ)))).Nonempty ↔
      ¬ (v 1 ≤ v 0 ∧ v 0 ≤ 0) := by
    rw [nonempty_inter_shift_iff_exists_sub]
    constructor
    · intro h ⟨h10, h0⟩; exact h ⟨![0, v 1 - v 0],
        mem_intRay_neg_e1_iff.mpr ⟨rfl, sub_nonpos.mpr h10⟩,
        mem_intRay_diag_iff.mpr ⟨by simp [h0], by simp⟩⟩
    · intro h ⟨x, hx1, hx2⟩
      rcases mem_intRay_neg_e1_iff.mp hx1 with ⟨hx10, hx11⟩
      rcases mem_intRay_diag_iff.mp hx2 with ⟨hx20, hx21⟩
      simp only [Pi.sub_apply] at hx20 hx21
      exact h ⟨by linarith, by linarith⟩
  have hn21 : ¬ ((r2 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (r1 : Set (Fin 2 → ℝ)))).Nonempty ↔
      ¬ (0 ≤ v 0 ∧ v 0 ≤ v 1) := by
    rw [nonempty_inter_shift_iff_exists_sub]
    constructor
    · intro h ⟨h0, h01⟩; exact h ⟨![v 0, v 0], mem_intRay_diag_iff.mpr ⟨h0, rfl⟩,
        mem_intRay_neg_e1_iff.mpr ⟨sub_self _, sub_nonpos.mpr h01⟩⟩
    · intro h ⟨x, hx2, hx1⟩
      rcases mem_intRay_diag_iff.mp hx2 with ⟨hx20, hx21⟩
      rcases mem_intRay_neg_e1_iff.mp hx1 with ⟨hx10, hx11⟩
      simp only [Pi.sub_apply] at hx10 hx11
      exact h ⟨by linarith, by linarith⟩
  have hne01_iff := not_iff_not.mp hn01
  have hne10_iff := not_iff_not.mp hn10
  have hne02_iff := not_iff_not.mp hn02
  have hne20_iff := not_iff_not.mp hn20
  have hne12_iff := not_iff_not.mp hn12
  have hne21_iff := not_iff_not.mp hn21
  have huniq : ∀ {a b : _root_.PointedCone ℝ (Fin 2 → ℝ)},
      (a, b) ∈ [(r0, r1), (r1, r0), (r0, r2), (r2, r0), (r1, r2), (r2, r1)] →
      a ∈ standardTropLineFan2D.cones → b ∈ standardTropLineFan2D.cones →
      PaperLib.PointedCone.IsStableConePair a b →
      ((a : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (b : Set (Fin 2 → ℝ)))).Nonempty →
      a ⊓ b = ⊥ → PaperLib.PointedCone.coneLatticeIndex a b = 1 →
      (∀ q : _root_.PointedCone ℝ (Fin 2 → ℝ) × _root_.PointedCone ℝ (Fin 2 → ℝ),
        q.1 ∈ standardTropLineFan2D.cones → q.2 ∈ standardTropLineFan2D.cones →
        PaperLib.PointedCone.IsStableConePair q.1 q.2 →
        ((q.1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (q.2 : Set (Fin 2 → ℝ)))).Nonempty →
        q = (a, b)) →
      ∃ p : _root_.PointedCone ℝ (Fin 2 → ℝ) × _root_.PointedCone ℝ (Fin 2 → ℝ),
        p.1 ∈ standardTropLineFan2D.cones ∧ p.2 ∈ standardTropLineFan2D.cones ∧
          PaperLib.PointedCone.IsStableConePair p.1 p.2 ∧
          ((p.1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (p.2 : Set (Fin 2 → ℝ)))).Nonempty ∧
          p.1 ⊓ p.2 = ⊥ ∧
          PaperLib.PointedCone.coneLatticeIndex p.1 p.2 = 1 ∧
          ∀ q : _root_.PointedCone ℝ (Fin 2 → ℝ) × _root_.PointedCone ℝ (Fin 2 → ℝ),
            q.1 ∈ standardTropLineFan2D.cones → q.2 ∈ standardTropLineFan2D.cones →
            PaperLib.PointedCone.IsStableConePair q.1 q.2 →
            ((q.1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (q.2 : Set (Fin 2 → ℝ)))).Nonempty →
            q = p := by
    intro a b _ ha hb hst hne hinf hidx honly
    exact ⟨(a, b), ha, hb, hst, hne, hinf, hidx, honly⟩
  rcases lt_or_gt_of_ne hv0 with hlt0 | hgt0 <;> rcases lt_or_gt_of_ne hv1 with hlt1 | hgt1
  · rcases lt_or_gt_of_ne hv01 with hlt01 | hgt01
    · refine huniq (a := r0) (b := r2) (by simp) hr0 hr2 hst02 (hne02_iff.mpr ⟨hlt01.le, hlt1.le⟩)
        hinf02 hidx02 fun ⟨q₁, q₂⟩ hq1 hq2 hqst hqne ↦ ?_
      rcases mem_cones_standardTropLineFan2D_iff.mp hq1 with rfl | rfl | rfl <;>
        rcases mem_cones_standardTropLineFan2D_iff.mp hq2 with rfl | rfl | rfl
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inr rfl))
      · exfalso; linarith [(hne01_iff.mp hqne).2]
      · rfl
      · exfalso; linarith [(hne10_iff.mp hqne).1]
      · exact absurd hqst (hnot_self (i₀ := 1) (Or.inr rfl))
      · exfalso; linarith [(hne12_iff.mp hqne).1]
      · exfalso; linarith [(hne20_iff.mp hqne).1]
      · exfalso; linarith [(hne21_iff.mp hqne).1]
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inl rfl))
    · refine huniq (a := r1) (b := r2) (by simp) hr1 hr2 hst12 (hne12_iff.mpr ⟨hgt01.le, hlt0.le⟩)
        hinf12 hidx12 fun ⟨q₁, q₂⟩ hq1 hq2 hqst hqne ↦ ?_
      rcases mem_cones_standardTropLineFan2D_iff.mp hq1 with rfl | rfl | rfl <;>
        rcases mem_cones_standardTropLineFan2D_iff.mp hq2 with rfl | rfl | rfl
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inr rfl))
      · exfalso; linarith [(hne01_iff.mp hqne).2]
      · exfalso; linarith [(hne02_iff.mp hqne).1]
      · exfalso; linarith [(hne10_iff.mp hqne).1]
      · exact absurd hqst (hnot_self (i₀ := 1) (Or.inr rfl))
      · rfl
      · exfalso; linarith [(hne20_iff.mp hqne).1]
      · exfalso; linarith [(hne21_iff.mp hqne).1]
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inl rfl))
  · refine huniq (a := r0) (b := r1) (by simp) hr0 hr1 hst01 (hne01_iff.mpr ⟨hlt0.le, hgt1.le⟩)
      hinf01 hidx01 fun ⟨q₁, q₂⟩ hq1 hq2 hqst hqne ↦ ?_
    rcases mem_cones_standardTropLineFan2D_iff.mp hq1 with rfl | rfl | rfl <;>
      rcases mem_cones_standardTropLineFan2D_iff.mp hq2 with rfl | rfl | rfl
    · exact absurd hqst (hnot_self (i₀ := 0) (Or.inr rfl))
    · rfl
    · exfalso; linarith [(hne02_iff.mp hqne).2]
    · exfalso; linarith [(hne10_iff.mp hqne).1]
    · exact absurd hqst (hnot_self (i₀ := 1) (Or.inr rfl))
    · exfalso; linarith [(hne12_iff.mp hqne).1]
    · exfalso; linarith [(hne20_iff.mp hqne).2]
    · exfalso; linarith [(hne21_iff.mp hqne).1]
    · exact absurd hqst (hnot_self (i₀ := 0) (Or.inl rfl))
  · refine huniq (a := r1) (b := r0) (by simp) hr1 hr0 hst01.symm
      (hne10_iff.mpr ⟨hgt0.le, hlt1.le⟩) (inf_comm r1 r0 ▸ hinf01)
      (PaperLib.PointedCone.coneLatticeIndex_comm r1 r0 ▸ hidx01)
      fun ⟨q₁, q₂⟩ hq1 hq2 hqst hqne ↦ ?_
    rcases mem_cones_standardTropLineFan2D_iff.mp hq1 with rfl | rfl | rfl <;>
      rcases mem_cones_standardTropLineFan2D_iff.mp hq2 with rfl | rfl | rfl
    · exact absurd hqst (hnot_self (i₀ := 0) (Or.inr rfl))
    · exfalso; linarith [(hne01_iff.mp hqne).1]
    · exfalso; linarith [(hne02_iff.mp hqne).1]
    · rfl
    · exact absurd hqst (hnot_self (i₀ := 1) (Or.inr rfl))
    · exfalso; linarith [(hne12_iff.mp hqne).2]
    · exfalso; linarith [(hne20_iff.mp hqne).1]
    · exfalso; linarith [(hne21_iff.mp hqne).2]
    · exact absurd hqst (hnot_self (i₀ := 0) (Or.inl rfl))
  · rcases lt_or_gt_of_ne hv01 with hlt01 | hgt01
    · refine huniq (a := r2) (b := r1) (by simp) hr2 hr1 hst12.symm
        (hne21_iff.mpr ⟨hgt0.le, hlt01.le⟩) (inf_comm r2 r1 ▸ hinf12)
        (PaperLib.PointedCone.coneLatticeIndex_comm r2 r1 ▸ hidx12)
        fun ⟨q₁, q₂⟩ hq1 hq2 hqst hqne ↦ ?_
      rcases mem_cones_standardTropLineFan2D_iff.mp hq1 with rfl | rfl | rfl <;>
        rcases mem_cones_standardTropLineFan2D_iff.mp hq2 with rfl | rfl | rfl
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inr rfl))
      · exfalso; linarith [(hne01_iff.mp hqne).1]
      · exfalso; linarith [(hne02_iff.mp hqne).2]
      · exfalso; linarith [(hne10_iff.mp hqne).2]
      · exact absurd hqst (hnot_self (i₀ := 1) (Or.inr rfl))
      · exfalso; linarith [(hne12_iff.mp hqne).2]
      · exfalso; linarith [(hne20_iff.mp hqne).2]
      · rfl
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inl rfl))
    · refine huniq (a := r2) (b := r0) (by simp) hr2 hr0 hst02.symm
        (hne20_iff.mpr ⟨hgt1.le, hgt01.le⟩) (inf_comm r2 r0 ▸ hinf02)
        (PaperLib.PointedCone.coneLatticeIndex_comm r2 r0 ▸ hidx02)
        fun ⟨q₁, q₂⟩ hq1 hq2 hqst hqne ↦ ?_
      rcases mem_cones_standardTropLineFan2D_iff.mp hq1 with rfl | rfl | rfl <;>
        rcases mem_cones_standardTropLineFan2D_iff.mp hq2 with rfl | rfl | rfl
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inr rfl))
      · exfalso; linarith [(hne01_iff.mp hqne).1]
      · exfalso; linarith [(hne02_iff.mp hqne).2]
      · exfalso; linarith [(hne10_iff.mp hqne).2]
      · exact absurd hqst (hnot_self (i₀ := 1) (Or.inr rfl))
      · exfalso; linarith [(hne12_iff.mp hqne).2]
      · rfl
      · exfalso; linarith [(hne21_iff.mp hqne).2]
      · exact absurd hqst (hnot_self (i₀ := 0) (Or.inl rfl))

/-- For every generic shift $v \in \mathbb{R}^2$, the self-intersection
`stableInter standardTropLineFan2D standardTropLineFan2D v` has unique cone `⊥`. -/
theorem cones_stableInter_standardTropLineFan2D_of_isGenericShift {v : Fin 2 → ℝ}
    (hv : IsGenericShift standardTropLineFan2D standardTropLineFan2D v) :
    (stableInter standardTropLineFan2D standardTropLineFan2D v).cones = {⊥} := by
  obtain ⟨hbot, p, hp1, hp2, hpst, hpne, hpinf, -, -⟩ := standardTropLineFan2D_pair_active_iff hv
  ext C
  rw [mem_cones_stableInter_iff, Finset.mem_singleton]
  refine ⟨fun ⟨C₁, h₁, C₂, h₂, hst, hne, heq⟩ ↦ heq ▸ hbot C₁ C₂ h₁ h₂ hst hne, ?_⟩
  rintro rfl
  exact ⟨p.1, hp1, p.2, hp2, hpst, hpne, hpinf⟩

/-- For every generic shift $v \in \mathbb{R}^2$, the Fulton–Sturmfels self-intersection weight of
`standardTropLineFan2D` at the origin `⊥` is exactly $1$. -/
theorem weight_bot_stableInter_standardTropLineFan2D_of_isGenericShift {v : Fin 2 → ℝ}
    (hv : IsGenericShift standardTropLineFan2D standardTropLineFan2D v) :
    (stableInter standardTropLineFan2D standardTropLineFan2D v).weight ⊥ = 1 := by
  classical
  obtain ⟨_, p, hp1, hp2, hpst, hpne, hpinf, hpidx, hp_uniq⟩ :=
    standardTropLineFan2D_pair_active_iff hv
  rw [weight_stableInter_eq]
  have hfilt :
      ((standardTropLineFan2D.cones ×ˢ standardTropLineFan2D.cones).filter (fun q ↦
        PaperLib.PointedCone.IsStableConePair q.1 q.2 ∧
          ((q.1 : Set (Fin 2 → ℝ)) ∩ ((fun x ↦ v + x) '' (q.2 : Set (Fin 2 → ℝ)))).Nonempty ∧
          q.1 ⊓ q.2 = ⊥)) = {p} := by
    ext q
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hq1, hq2⟩, hst, hne, _⟩ ↦ hp_uniq q hq1 hq2 hst hne,
      fun hq ↦ hq ▸ ⟨⟨hp1, hp2⟩, hpst, hpne, hpinf⟩⟩
  rw [hfilt, Finset.sum_singleton, hpidx]
  have hp1_wt : standardTropLineFan2D.weight p.1 = 1 := by
    rcases mem_cones_standardTropLineFan2D_iff.mp hp1 with h | h | h <;>
      rw [h, weight_standardTropLineFan2D]
  have hp2_wt : standardTropLineFan2D.weight p.2 = 1 := by
    rcases mem_cones_standardTropLineFan2D_iff.mp hp2 with h | h | h <;>
      rw [h, weight_standardTropLineFan2D]
  rw [hp1_wt, hp2_wt, one_mul, one_mul]

end StandardTropLineSelfInter

end WeightedConeComplex

section PlanarStableIntersectionWitnesses

namespace PointedCone

open _root_.PointedCone

/-- Positive-slope diagonal line cone $\mathbb{R}(1, 1) \subseteq \mathbb{R}^2$. -/
private def diagLinePos2D : _root_.PointedCone ℝ (Fin 2 → ℝ) :=
  intRay ![1, 1] ⊔ intRay ![-1, -1]

/-- Negative-slope diagonal line cone $\mathbb{R}(1, -1) \subseteq \mathbb{R}^2$. -/
private def diagLineNeg2D : _root_.PointedCone ℝ (Fin 2 → ℝ) :=
  intRay ![1, -1] ⊔ intRay ![-1, 1]

private lemma mem_diagLinePos2D_iff {x : Fin 2 → ℝ} : x ∈ diagLinePos2D ↔ x 0 = x 1 := by
  constructor
  · intro hx
    have hle : diagLinePos2D ≤
        _root_.PointedCone.ofSubmodule (Submodule.span ℝ ({![1, 1]} : Set (Fin 2 → ℝ))) := by
      refine sup_le ?_ ?_
      · exact (_root_.PointedCone.hull_le_span ℝ _).trans (Submodule.span_mono fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]; ext i; fin_cases i <;> simp)
      · refine Submodule.span_le.mpr fun _ h ↦ ?_
        rw [Set.mem_singleton_iff.mp h]
        have heq : intVecToReal (![-1, -1] : Fin 2 → ℤ) = (-1 : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num
        rw [heq]
        exact Submodule.smul_mem _ (-1 : ℝ) (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.mp (hle hx) with ⟨c, rfl⟩
    rfl
  · intro hx01
    rcases le_or_gt 0 (x 0) with hpos | hneg
    · have hmem : x ∈ intRay (![1, 1] : Fin 2 → ℤ) := by
        rw [intRay_def, _root_.PointedCone.mem_hull_singleton]
        refine ⟨x 0, hpos, ?_⟩
        ext i; fin_cases i <;> simp [hx01]
      exact Submodule.mem_sup_left hmem
    · have hmem : x ∈ intRay (![-1, -1] : Fin 2 → ℤ) := by
        rw [intRay_def, _root_.PointedCone.mem_hull_singleton]
        refine ⟨-x 0, by linarith, ?_⟩
        ext i; fin_cases i <;> simp [hx01]
      exact Submodule.mem_sup_right hmem

private lemma mem_diagLineNeg2D_iff {x : Fin 2 → ℝ} : x ∈ diagLineNeg2D ↔ x 0 = -x 1 := by
  constructor
  · intro hx
    have hle : diagLineNeg2D ≤
        _root_.PointedCone.ofSubmodule (Submodule.span ℝ ({![1, -1]} : Set (Fin 2 → ℝ))) := by
      refine sup_le ?_ ?_
      · exact (_root_.PointedCone.hull_le_span ℝ _).trans (Submodule.span_mono fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]; ext i; fin_cases i <;> simp)
      · refine Submodule.span_le.mpr fun _ h ↦ ?_
        rw [Set.mem_singleton_iff.mp h]
        have heq : intVecToReal (![-1, 1] : Fin 2 → ℤ) = (-1 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num
        rw [heq]
        exact Submodule.smul_mem _ (-1 : ℝ) (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.mp (hle hx) with ⟨c, rfl⟩
    simp
  · intro hx01
    rcases le_or_gt 0 (x 0) with hpos | hneg
    · have hmem : x ∈ intRay (![1, -1] : Fin 2 → ℤ) := by
        rw [intRay_def, _root_.PointedCone.mem_hull_singleton]
        refine ⟨x 0, hpos, ?_⟩
        ext i; fin_cases i <;> simp [hx01]
      exact Submodule.mem_sup_left hmem
    · have hmem : x ∈ intRay (![-1, 1] : Fin 2 → ℤ) := by
        rw [intRay_def, _root_.PointedCone.mem_hull_singleton]
        refine ⟨-x 0, by linarith, ?_⟩
        ext i; fin_cases i <;> simp [hx01]
      exact Submodule.mem_sup_right hmem

private lemma coneSpan_diagLinePos2D :
    diagLinePos2D.coneSpan = Submodule.span ℝ ({![1, 1]} : Set (Fin 2 → ℝ)) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hle : diagLinePos2D.coneSpan ≤ Submodule.span ℝ ({![1, 1]} : Set (Fin 2 → ℝ)) :=
      Submodule.span_le.mpr fun y hy ↦ Submodule.mem_span_singleton.mpr
        ⟨y 0, by ext i; fin_cases i <;> simp [(mem_diagLinePos2D_iff.mp hy)]⟩
    exact Submodule.mem_span_singleton.mp (hle hx)
  · rintro ⟨c, rfl⟩
    exact diagLinePos2D.subset_coneSpan (mem_diagLinePos2D_iff.mpr rfl)

private lemma coneSpan_diagLineNeg2D :
    diagLineNeg2D.coneSpan = Submodule.span ℝ ({![1, -1]} : Set (Fin 2 → ℝ)) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hle : diagLineNeg2D.coneSpan ≤ Submodule.span ℝ ({![1, -1]} : Set (Fin 2 → ℝ)) :=
      Submodule.span_le.mpr fun y hy ↦ Submodule.mem_span_singleton.mpr
        ⟨y 0, by
          have hy' := mem_diagLineNeg2D_iff.mp hy
          ext i; fin_cases i <;> simp [hy']⟩
    exact Submodule.mem_span_singleton.mp (hle hx)
  · rintro ⟨c, rfl⟩
    exact diagLineNeg2D.subset_coneSpan (mem_diagLineNeg2D_iff.mpr (by simp))

private lemma coneDim_diagLinePos2D : diagLinePos2D.coneDim = 1 := by
  rw [coneDim_def, coneSpan_diagLinePos2D]
  exact finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; norm_num at h0

private lemma coneDim_diagLineNeg2D : diagLineNeg2D.coneDim = 1 := by
  rw [coneDim_def, coneSpan_diagLineNeg2D]
  exact finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; norm_num at h0

private lemma diagLinePos2D_inf_diagLineNeg2D : diagLinePos2D ⊓ diagLineNeg2D = ⊥ :=
  le_bot_iff.mp fun x ⟨hx, hy⟩ ↦ (Submodule.mem_bot ℝ).mpr <| by
    have h1 := mem_diagLinePos2D_iff.mp hx
    have h2 := mem_diagLineNeg2D_iff.mp hy
    ext i; fin_cases i <;> dsimp <;> linarith

/-- The planar diagonal lines $\mathbb{R}(1, 1)$ and $\mathbb{R}(1, -1)$ form a stable cone pair in
$\mathbb{R}^2$. -/
private theorem isStableConePair_diagLine2D : IsStableConePair diagLinePos2D diagLineNeg2D := by
  refine ⟨?_, ?_⟩
  · have htop : (diagLinePos2D.coneSpan ⊔ diagLineNeg2D.coneSpan :
        Submodule ℝ (Fin 2 → ℝ)) = ⊤ := top_unique fun x _ ↦ by
      have hx : x = ((x 0 + x 1) / 2) • (![1, 1] : Fin 2 → ℝ) +
          ((x 0 - x 1) / 2) • (![1, -1] : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> dsimp <;> ring
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left <| coneSpan_diagLinePos2D.symm ▸
          Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.mem_sup_right <| coneSpan_diagLineNeg2D.symm ▸
          Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · rw [diagLinePos2D_inf_diagLineNeg2D, coneDim_bot, coneDim_diagLinePos2D,
      coneDim_diagLineNeg2D]

/-- Non-tautology witness: self-pair `(diagLinePos2D, diagLinePos2D)` is not a stable cone pair. -/
private theorem not_isStableConePair_diagLinePos2D_self :
    ¬ IsStableConePair diagLinePos2D diagLinePos2D := by
  intro h
  have h1 := h.1
  rw [sup_idem, ← coneDim_def, coneDim_diagLinePos2D] at h1
  omega

/-- The planar diagonal lines $\mathbb{R}(1, 1)$ and $\mathbb{R}(1, -1)$ intersect with lattice
index multiplicity $[\mathbb{Z}^2 : \mathbb{Z}(1, 1) + \mathbb{Z}(1, -1)] = 2$. -/
private theorem coneLatticeIndex_diagLine2D :
    coneLatticeIndex diagLinePos2D diagLineNeg2D = 2 := by
  rw [coneLatticeIndex_def]
  let H := diagLinePos2D.coneLattice ⊔ diagLineNeg2D.coneLattice
  have hmemH : ∀ u : Fin 2 → ℤ, u ∈ H ↔ (u 0 + u 1) % 2 = 0 := by
    intro u
    constructor
    · intro hu
      rcases AddSubgroup.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
      rw [mem_coneLattice_iff, coneSpan_diagLinePos2D, Submodule.mem_span_singleton] at ha
      rw [mem_coneLattice_iff, coneSpan_diagLineNeg2D, Submodule.mem_span_singleton] at hb
      rcases ha with ⟨ca, hca⟩
      rcases hb with ⟨cb, hcb⟩
      have ha01 : a 0 = a 1 := Int.cast_injective (α := ℝ) <| by
        have h0 := congrFun hca 0; have h1 := congrFun hca 1
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          mul_one, intVecToReal_apply] at h0 h1
        exact h0.symm.trans h1
      have hb01 : b 0 = -b 1 := Int.cast_injective (α := ℝ) <| by
        have h0 := congrFun hcb 0; have h1 := congrFun hcb 1
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          mul_one, mul_neg, intVecToReal_apply] at h0 h1
        push_cast; linarith
      have hsum : (a + b) 0 + (a + b) 1 = 2 * a 0 := by
        simp only [Pi.add_apply]; omega
      omega
    · intro heven
      let k : ℤ := (u 0 + u 1) / 2
      let m : ℤ := u 0 - k
      have hk_mem : k • (![1, 1] : Fin 2 → ℤ) ∈ diagLinePos2D.coneLattice := by
        rw [mem_coneLattice_iff, coneSpan_diagLinePos2D]
        have heq : intVecToReal (k • (![1, 1] : Fin 2 → ℤ)) = (k : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> simp
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hm_mem : m • (![1, -1] : Fin 2 → ℤ) ∈ diagLineNeg2D.coneLattice := by
        rw [mem_coneLattice_iff, coneSpan_diagLineNeg2D]
        have heq : intVecToReal (m • (![1, -1] : Fin 2 → ℤ)) =
            (m : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> simp
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hu_eq : u = k • (![1, 1] : Fin 2 → ℤ) + m • (![1, -1] : Fin 2 → ℤ) := by
        ext i; fin_cases i <;> dsimp [k, m] <;> omega
      rw [hu_eq]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hk_mem)
        (AddSubgroup.mem_sup_right hm_mem)
  rw [AddSubgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨![1, 0], ?_, fun b ↦ ?_⟩
  · rw [hmemH]; norm_num
  · rw [hmemH, hmemH]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Positive witness for `IsStableConePair` with nontrivial lattice index multiplicity $2$ on
$\mathbb{R}^2$. -/
theorem exists_isStableConePair_index_two_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (C₁ C₂ : _root_.PointedCone ℝ (Fin 2 → ℝ)),
      C₁.IsRationalCone ∧ C₂.IsRationalCone ∧
      IsStableConePair C₁ C₂ ∧ coneLatticeIndex C₁ C₂ = 2 :=
  ⟨inferInstance, diagLinePos2D, diagLineNeg2D,
    (isRationalCone_intRay _).sup (isRationalCone_intRay _),
    (isRationalCone_intRay _).sup (isRationalCone_intRay _),
    isStableConePair_diagLine2D, coneLatticeIndex_diagLine2D⟩

/-- Negative witness for `IsStableConePair` on nontrivial $\mathbb{R}^2$. -/
theorem exists_not_isStableConePair_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (C₁ C₂ : _root_.PointedCone ℝ (Fin 2 → ℝ)),
      C₁.IsRationalCone ∧ C₂.IsRationalCone ∧ ¬ IsStableConePair C₁ C₂ :=
  ⟨inferInstance, diagLinePos2D, diagLinePos2D,
    (isRationalCone_intRay _).sup (isRationalCone_intRay _),
    (isRationalCone_intRay _).sup (isRationalCone_intRay _),
    not_isStableConePair_diagLinePos2D_self⟩

end PointedCone

end PlanarStableIntersectionWitnesses

end PaperLib
