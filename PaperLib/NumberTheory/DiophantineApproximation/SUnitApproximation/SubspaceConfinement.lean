module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.SUnitApproximation.PseudoPisot
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import PaperLib.NumberTheory.DiophantineApproximation.SUnitApproximation.ConjugateLinearForm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.Affine
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Height.SInteger
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.NumberField.PlacesOver.Relative
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Subspace Confinement and Ratio/Subsum Reductions for Corvaja–Zannier

This module establishes the Schmidt Subspace Theorem confinement step and the inductive
field-degree and $S$-unit subsum reductions used in the proof of the Corvaja–Zannier theorem,
together with the supporting dual-vector hyperplane-annihilation lemma for proper finite-dimensional
subspaces. All results are proved under standard Lean axioms.

## Main results

- `PaperLib.Submodule.exists_ne_zero_sum_mul_eq_zero_of_ne_top`: every proper $K$-subspace of
  $K^\kappa$ (for finite $\kappa$) is annihilated by a nonzero linear form
  $y \mapsto \sum_{j \in \kappa} c_j y_j$.
- `PaperLib.IntermediateField.finite_of_corvajaZannier_ratio`: finiteness of Corvaja–Zannier pairs
  $(q, u)$ on a fixed field $F = \mathbb{Q}(u)$ when two distinct embeddings $\psi_1 \neq \psi_2$
  satisfy $\psi_1(u) = \lambda \psi_2(u)$ for fixed $\lambda \in L$, by induction on
  $[F : \mathbb{Q}]$.
- `PaperLib.IntermediateField.finite_of_corvajaZannier_vanish_subsum`: finiteness of Corvaja–Zannier
  pairs when a nonempty subsum of $\sum_k a_k \tau(\psi_k)(u)$ vanishes, via finiteness of
  projectivized nondegenerate $S$-unit hyperplane solutions.
- `PaperLib.IntermediateField.finite_of_corvajaZannier_linearForm_bound`: finiteness of
  Corvaja–Zannier pairs satisfying a nondegenerate Galois linear-form upper bound.
- `PaperLib.IntermediateField.exists_subspaces_finset_of_corvajaZannier`: confinement of all
  Corvaja–Zannier pairs $(q, u)$ with $H(u)$ sufficiently large into a finite collection of
  proper $\mathbb{Q}$-subspaces of $\mathbb{Q}^{d + 1}$ via the Schmidt Subspace Theorem.

## References

- P. Corvaja and U. Zannier, *On the rational approximations to the powers of an algebraic number:
  Solution of two problems of Mahler and Mendès France*, Acta Math. **193** (2004), 175–191,
  `doi:10.1007/bf02392563`.
- W. M. Schmidt, *Norm Form Equations*, Ann. of Math. **96** (1972), 526–551,
  `doi:10.2307/1970824`.
- H. P. Schlickewei, *The $p$-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. **29** (1977),
  267–270, `doi:10.1007/bf01220404`.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**, Springer,
  1980, `doi:10.1007/bfb0087376`.
- W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in
  Mathematics **1467**, Springer, 1991, `doi:10.1007/bfb0098246`, `ISBN 9783540540588`.
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001,
  `doi:10.1017/cbo9780511542879`, `ISBN 9780521846158`.
-/

public section

open AbsoluteValue Finset Height IsDedekindDomain Module NumberField
open PaperLib.DiophantineApproximation
open scoped IntermediateField NumberField

section SubspaceConfinementHelpers

private lemma finitePlace_val_ne_infinitePlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (w : InfinitePlace K) : v.1 ≠ w.1 := fun heq ↦ by
  have h2 : v.1 (2 : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show w (2 : K) = 2 by simpa using w.map_natCast 2]

end SubspaceConfinementHelpers

namespace PaperLib.Submodule

/-- Every proper `K`-subspace `W ≠ ⊤` of `κ → K` (for finite `κ`) is annihilated by a nonzero
linear functional `y ↦ ∑ j, c j * y j`. -/
theorem exists_ne_zero_sum_mul_eq_zero_of_ne_top {K κ : Type*} [Field K] [Fintype κ]
    {W : _root_.Submodule K (κ → K)} (hW : W ≠ ⊤) :
    ∃ c : κ → K, c ≠ 0 ∧ ∀ y ∈ W, ∑ j : κ, c j * y j = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : κ → K, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero K
    ((_root_.Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Dual K (κ → K) := ψ.comp W.mkQ
  have hdecomp (u : κ → K) : u = ∑ j : κ, u j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun j ↦ φ (Pi.single j 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0
      rw [_root_.Submodule.mkQ_apply, (_root_.Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

end PaperLib.Submodule

namespace PaperLib.IntermediateField

/-- Finiteness of Corvaja–Zannier pairs `(q, u)` generating `F = ℚ⟮u⟯` along which two distinct
embeddings `ψ₁ ≠ ψ₂ : F →ₐ[ℚ] L` have a constant ratio `ψ₁(u) = lam * ψ₂(u)`. -/
theorem finite_of_corvajaZannier_ratio {d : ℕ} (hd : 1 ≤ d)
    (F : _root_.IntermediateField ℚ ℝ) [FiniteDimensional ℚ F] (hF_deg : Module.finrank ℚ F = d)
    {L : Type*} [Field L] [Algebra ℚ L] {Γ : Subgroup ℝˣ}
    (halgΓ : ∀ u ∈ Γ, IsAlgebraic ℚ (u : ℝ))
    {δ : ℝ} (hδ₀ : δ ≠ 0) (hδalg : IsAlgebraic ℚ δ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ B : ℝ,
      {p : ℤ × Γ |
        1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
        0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
        _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
          _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
            |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
        _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ≤ B}.Finite)
    (hih : ∀ d' : ℕ, d' < d → 1 ≤ d' →
      ∀ δ' : ℝ, δ' ≠ 0 → IsAlgebraic ℚ δ' → ∀ ε' : ℝ, 0 < ε' →
        {p : ℤ × Γ |
          Module.finrank ℚ ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = d' ∧
          1 < |δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
          ¬ IsPseudoPisot (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          0 < _root_.Real.distInt (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          _root_.Real.distInt (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
            _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε') *
              |(p.1 : ℝ)| ^ (-(d' : ℝ) - ε')}.Finite)
    (ψ₁ ψ₂ : F →ₐ[ℚ] L) (hψ_ne : ψ₁ ≠ ψ₂) (lam : L) :
    {p : ℤ × Γ |
      ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
      1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
      ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
        _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
          |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
      ∀ huF : ((p.2 : ℝˣ) : ℝ) ∈ F,
        ψ₁ ⟨((p.2 : ℝˣ) : ℝ), huF⟩ = lam * ψ₂ ⟨((p.2 : ℝˣ) : ℝ), huF⟩}.Finite := by
  classical
  let Tset := {p : ℤ × Γ |
    ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
    1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
    ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
    0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
    _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
      _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
        |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
    ∀ huF : ((p.2 : ℝˣ) : ℝ) ∈ F,
      ψ₁ ⟨((p.2 : ℝˣ) : ℝ), huF⟩ = lam * ψ₂ ⟨((p.2 : ℝˣ) : ℝ), huF⟩}
  by_cases hne : Tset.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne; change Tset.Finite; rw [hne]; exact Set.finite_empty
  rcases hne with ⟨⟨q₀, u₀⟩, hu₀F, _, _, _, _, hrel₀⟩
  have hu₀_in : ((u₀ : ℝˣ) : ℝ) ∈ F :=
    hu₀F ▸ _root_.IntermediateField.mem_adjoin_simple_self ℚ ((u₀ : ℝˣ) : ℝ)
  let u₀_F : F := ⟨((u₀ : ℝˣ) : ℝ), hu₀_in⟩
  have hu₀_F_ne : u₀_F ≠ 0 := fun h0 ↦ (u₀ : ℝˣ).ne_zero (congrArg Subtype.val h0)
  let δ' : ℝ := δ * ((u₀ : ℝˣ) : ℝ)
  have hδ'₀ : δ' ≠ 0 := mul_ne_zero hδ₀ (u₀ : ℝˣ).ne_zero
  have hδ'alg : IsAlgebraic ℚ δ' := hδalg.mul (halgΓ u₀.1 u₀.2)
  let B_u : ℝ := _root_.NumberField.absMulHeight₁ ((u₀ : ℝˣ) : ℝ) ^ 2
  have hdeg_lt (u : Γ) (huF : ((u : ℝˣ) : ℝ) ∈ F)
      (hrel : ψ₁ ⟨((u : ℝˣ) : ℝ), huF⟩ = lam * ψ₂ ⟨((u : ℝˣ) : ℝ), huF⟩) :
      Module.finrank ℚ ℚ⟮(((u₀⁻¹ * u : Γ) : ℝˣ) : ℝ)⟯ < d := by
    let u' : Γ := u₀⁻¹ * u
    have hu'_coe : ((u' : ℝˣ) : ℝ) = ((u₀ : ℝˣ) : ℝ)⁻¹ * ((u : ℝˣ) : ℝ) := by simp [u']
    have hu'_in : ((u' : ℝˣ) : ℝ) ∈ F := by
      rw [hu'_coe]; exact F.mul_mem (F.inv_mem hu₀_in) huF
    let u'_F : F := ⟨((u' : ℝˣ) : ℝ), hu'_in⟩
    have hu'_F_eq : u'_F = u₀_F⁻¹ * ⟨((u : ℝˣ) : ℝ), huF⟩ := Subtype.ext hu'_coe
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have h1 : ψ₁ u₀_F = 0 := by
        have := hrel₀ hu₀_in
        rw [h0, zero_mul] at this
        exact this
      exact hu₀_F_ne ((map_eq_zero_iff ψ₁ ψ₁.injective).mp h1)
    have hψ_eq : ψ₁ u'_F = ψ₂ u'_F := by
      have hrel₀' : ψ₁ u₀_F = lam * ψ₂ u₀_F := hrel₀ hu₀_in
      rw [hu'_F_eq, map_mul, map_mul, map_inv₀, map_inv₀, hrel₀', hrel]
      have hψ₂_ne : ψ₂ u₀_F ≠ 0 := (map_ne_zero_iff ψ₂ ψ₂.injective).mpr hu₀_F_ne
      field_simp [hψ₂_ne, hlam_ne]
    have hle_F : ℚ⟮((u' : ℝˣ) : ℝ)⟯ ≤ F :=
      _root_.IntermediateField.adjoin_simple_le_iff.mpr hu'_in
    have hfin_le : Module.finrank ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯ ≤ d := by
      rw [← hF_deg]; exact _root_.IntermediateField.finrank_le_of_le_right hle_F
    refine lt_of_le_of_ne hfin_le fun heq ↦ hψ_ne ?_
    have hF_eq' : ℚ⟮((u' : ℝˣ) : ℝ)⟯ = F :=
      _root_.IntermediateField.eq_of_le_of_finrank_eq hle_F (heq.trans hF_deg.symm)
    have htop_u' : _root_.IntermediateField.adjoin ℚ ({u'_F} : Set F) = ⊤ := by
      refine eq_top_iff.mpr fun y _ ↦ ?_
      have hy_in : (y : ℝ) ∈ ℚ⟮((u'_F : F) : ℝ)⟯ := by
        change (y : ℝ) ∈ ℚ⟮((u' : ℝˣ) : ℝ)⟯
        rw [hF_eq']
        exact y.2
      have hle_map : ℚ⟮((u'_F : F) : ℝ)⟯ ≤
          (_root_.IntermediateField.adjoin ℚ ({u'_F} : Set F)).map F.val :=
        _root_.IntermediateField.adjoin_simple_le_iff.mpr
          ⟨u'_F, _root_.IntermediateField.mem_adjoin_simple_self ℚ u'_F, rfl⟩
      have hmem_map := hle_map hy_in
      rw [_root_.IntermediateField.mem_map] at hmem_map
      rcases hmem_map with ⟨z, hz, hzy⟩
      exact Subtype.ext hzy ▸ hz
    let E : _root_.IntermediateField ℚ F :=
      { AlgHom.equalizer ψ₁ ψ₂ with
        inv_mem' := fun z hz ↦ by
          change ψ₁ z⁻¹ = ψ₂ z⁻¹; rw [map_inv₀, map_inv₀, hz] }
    have htop_le : ⊤ ≤ E := htop_u' ▸ _root_.IntermediateField.adjoin_simple_le_iff.mpr hψ_eq
    exact AlgHom.ext fun z ↦ htop_le _root_.IntermediateField.mem_top
  have hlarge_pairs :
      {p : ℤ × Γ | p ∈ Tset ∧ B_u < _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ)}.Finite := by
    let shift : ℤ × Γ → ℤ × Γ := fun p ↦ (p.1, u₀⁻¹ * p.2)
    have hshift_inj : Function.Injective shift := by
      rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
      have hq : q₁ = q₂ := congrArg Prod.fst h
      have hu : u₀⁻¹ * u₁ = u₀⁻¹ * u₂ := congrArg Prod.snd h
      exact Prod.ext hq (mul_left_cancel hu)
    let FinUnion : Set (ℤ × Γ) :=
      ⋃ d' ∈ (Finset.Icc 1 (d - 1) : Set ℕ),
        {p' : ℤ × Γ |
          Module.finrank ℚ ℚ⟮((p'.2 : ℝˣ) : ℝ)⟯ = d' ∧
          1 < |δ' * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)| ∧
          ¬ IsPseudoPisot (δ' * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)) ∧
          0 < _root_.Real.distInt (δ' * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)) ∧
          _root_.Real.distInt (δ' * (p'.1 : ℝ) * ((p'.2 : ℝˣ) : ℝ)) <
            _root_.NumberField.absMulHeight₁ ((p'.2 : ℝˣ) : ℝ) ^ (-(ε / 2)) *
              |(p'.1 : ℝ)| ^ (-(d' : ℝ) - ε / 2)}
    have hFinUnion_fin : FinUnion.Finite :=
      (Finset.Icc 1 (d - 1)).finite_toSet.biUnion fun d' hd' ↦
        hih d' (by have := (Finset.mem_Icc.mp hd').2; omega)
          (Finset.mem_Icc.mp hd').1 δ' hδ'₀ hδ'alg (ε / 2) (half_pos hε)
    refine (hFinUnion_fin.preimage hshift_inj.injOn).subset ?_
    rintro ⟨q, u⟩ ⟨⟨huF, hgt1, hnotpp, hpos, hlt, hrel⟩, hB_lt⟩
    have hu_in : ((u : ℝˣ) : ℝ) ∈ F :=
      huF ▸ _root_.IntermediateField.mem_adjoin_simple_self ℚ ((u : ℝˣ) : ℝ)
    let u' : Γ := u₀⁻¹ * u
    have hu'_alg : IsIntegral ℚ ((u' : ℝˣ) : ℝ) := (halgΓ u'.1 u'.2).isIntegral
    have : FiniteDimensional ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯ :=
      _root_.IntermediateField.adjoin.finiteDimensional hu'_alg
    have hd'_lt : Module.finrank ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯ < d := hdeg_lt u hu_in (hrel hu_in)
    have hd'_pos : 1 ≤ Module.finrank ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯ := Module.finrank_pos
    have hmul_eq : δ' * (q : ℝ) * ((u' : ℝˣ) : ℝ) = δ * (q : ℝ) * ((u : ℝˣ) : ℝ) := by
      simp only [δ', u', Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv,
        Units.val_inv_eq_inv_val]
      field_simp [(u₀ : ℝˣ).ne_zero]
    simp only [Set.mem_preimage, shift, FinUnion]
    refine Set.mem_iUnion₂.mpr ⟨Module.finrank ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯,
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hd'_pos, by omega⟩),
      rfl, hmul_eq.symm ▸ hgt1, hmul_eq.symm ▸ hnotpp, hmul_eq.symm ▸ hpos, ?_⟩
    rw [hmul_eq]
    refine hlt.trans_le ?_
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
    have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
    have hHu'_ge : 1 ≤ _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) :=
      _root_.NumberField.one_le_absMulHeight₁ _
    have hHu₀_ge : 1 ≤ _root_.NumberField.absMulHeight₁ ((u₀ : ℝˣ) : ℝ) :=
      _root_.NumberField.one_le_absMulHeight₁ _
    have hHu_ge : 1 ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
      _root_.NumberField.one_le_absMulHeight₁ _
    have hHu'_pos : 0 < _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) :=
      zero_lt_one.trans_le hHu'_ge
    have hHu_pos : 0 < _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
      zero_lt_one.trans_le hHu_ge
    have hHu'_le : _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) ≤
        _root_.NumberField.absMulHeight₁ ((u₀ : ℝˣ) : ℝ) *
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := by
      have : _root_.NumberField F := {}
      have hu'_coe : ((u' : ℝˣ) : ℝ) = ((u₀ : ℝˣ) : ℝ)⁻¹ * ((u : ℝˣ) : ℝ) := by simp [u']
      have hu'_in : ((u' : ℝˣ) : ℝ) ∈ F := by
        rw [hu'_coe]; exact F.mul_mem (F.inv_mem hu₀_in) hu_in
      let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
      let u'_F : F := ⟨((u' : ℝˣ) : ℝ), hu'_in⟩
      have hu'_F_eq : u'_F = u₀_F⁻¹ * u_F := Subtype.ext hu'_coe
      have h1 : _root_.NumberField.absMulHeight₁ u'_F =
        _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) :=
        (_root_.NumberField.absMulHeight₁_map F.val.toRingHom u'_F).symm
      have h2 : _root_.NumberField.absMulHeight₁ u₀_F⁻¹ =
        _root_.NumberField.absMulHeight₁ ((u₀ : ℝˣ) : ℝ) := by
        rw [_root_.NumberField.absMulHeight₁_inv]
        exact (_root_.NumberField.absMulHeight₁_map F.val.toRingHom u₀_F).symm
      have h3 : _root_.NumberField.absMulHeight₁ u_F =
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
        (_root_.NumberField.absMulHeight₁_map F.val.toRingHom u_F).symm
      rw [← h1, ← h2, ← h3, hu'_F_eq, _root_.NumberField.absMulHeight₁_eq_rpow,
        _root_.NumberField.absMulHeight₁_eq_rpow, _root_.NumberField.absMulHeight₁_eq_rpow,
        ← _root_.Real.mul_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_nonneg _)]
      exact _root_.Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_mul_le _ _)
        (by positivity)
    have hHu₀_le_u : _root_.NumberField.absMulHeight₁ ((u₀ : ℝˣ) : ℝ) ≤
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := by
      dsimp only [B_u] at hB_lt; nlinarith
    have hHu'_le_sq : _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) ≤
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ 2 := by nlinarith [hHu₀_le_u]
    have hH_pow_le : _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) ≤
        _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) ^ (-(ε / 2)) := by
      calc _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε)
          = (_root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (2 : ℕ)) ^ (-(ε / 2)) := by
            rw [← _root_.Real.rpow_natCast, ← _root_.Real.rpow_mul hHu_pos.le]; ring_nf
        _ ≤ _root_.NumberField.absMulHeight₁ ((u' : ℝˣ) : ℝ) ^ (-(ε / 2)) :=
            _root_.Real.rpow_le_rpow_of_nonpos hHu'_pos hHu'_le_sq (by linarith)
    have hq_pow_le : |(q : ℝ)| ^ (-(d : ℝ) - ε) ≤
        |(q : ℝ)| ^ (-(Module.finrank ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯ : ℝ) - ε / 2) := by
      refine _root_.Real.rpow_le_rpow_of_exponent_le hq_ge ?_
      have hd'_le : (Module.finrank ℚ ℚ⟮((u' : ℝˣ) : ℝ)⟯ : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast hd'_lt
      linarith
    exact mul_le_mul hH_pow_le hq_pow_le (_root_.Real.rpow_nonneg (abs_nonneg _) _)
      (_root_.Real.rpow_nonneg hHu'_pos.le _)
  exact ((hsmall B_u).union hlarge_pairs).subset fun p hp ↦ by
    by_cases hB : _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ≤ B_u
    · exact Or.inl ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hB⟩
    · exact Or.inr ⟨hp, not_le.mp hB⟩

/-- Finiteness of Corvaja–Zannier pairs `(q, u)` on `F` for which a nonempty subsum of
`∑ k : Fin m, a k * τ (ψ k) u` vanishes. -/
theorem finite_of_corvajaZannier_vanish_subsum {d : ℕ} (hd : 1 ≤ d)
    (F : _root_.IntermediateField ℚ ℝ) [FiniteDimensional ℚ F] (hF_deg : Module.finrank ℚ F = d)
    (L : _root_.IntermediateField ℚ ℂ) [_root_.NumberField L]
    (ι_F : F →ₐ[ℚ] L) (S_L : Finset (HeightOneSpectrum (𝓞 L)))
    {Γ : Subgroup ℝˣ} (halgΓ : ∀ u ∈ Γ, IsAlgebraic ℚ (u : ℝ))
    (φ_Γ : Γ →* Lˣ)
    (hφ_eq : ∀ u : Γ, ∀ huF : ((u : ℝˣ) : ℝ) ∈ F,
      ((φ_Γ u : Lˣ) : L) = ι_F ⟨((u : ℝˣ) : ℝ), huF⟩)
    (hS_Γ : ∀ u_L ∈ φ_Γ.range, ∀ σ : L ≃ₐ[ℚ] L,
      Units.map σ.toMonoidHom u_L ∈ (S_L : Set (HeightOneSpectrum (𝓞 L))).unit L)
    (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L))
    (hτ_apply : ∀ ψ : F →ₐ[ℚ] L, ∀ x : F, τ ψ (ι_F x) = ψ x)
    {δ : ℝ} (hδ₀ : δ ≠ 0) (hδalg : IsAlgebraic ℚ δ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ B : ℝ,
      {p : ℤ × Γ |
        1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
        0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
        _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
          _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
            |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
        _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ≤ B}.Finite)
    (hih : ∀ d' : ℕ, d' < d → 1 ≤ d' →
      ∀ δ' : ℝ, δ' ≠ 0 → IsAlgebraic ℚ δ' → ∀ ε' : ℝ, 0 < ε' →
        {p : ℤ × Γ |
          Module.finrank ℚ ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = d' ∧
          1 < |δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
          ¬ IsPseudoPisot (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          0 < _root_.Real.distInt (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
          _root_.Real.distInt (δ' * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
            _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε') *
              |(p.1 : ℝ)| ^ (-(d' : ℝ) - ε')}.Finite)
    {m : ℕ} (ψ : Fin m → (F →ₐ[ℚ] L)) (hψ_inj : Function.Injective ψ)
    (a : Fin m → L) (ha : ∀ k, a k ≠ 0) :
    {p : ℤ × Γ |
      ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
      1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
      ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
        _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
          |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
      ∃ J : Finset (Fin m), J.Nonempty ∧
        ∑ k ∈ J, a k * τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) = 0}.Finite := by
  classical
  have : _root_.NumberField L := {}
  let Subsets : Finset (Finset (Fin m)) := Finset.univ.powerset.filter fun J₁ ↦ 2 ≤ J₁.card
  have hpiece : ∀ J₁ ∈ Subsets,
      {p : ℤ × Γ |
        ℚ⟮((p.2 : ℝˣ) : ℝ)⟯ = F ∧
        1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
        ¬ IsPseudoPisot (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
        0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
        _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
          _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
            |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
        TauCeti.IsNondegenerateHomogeneousSolution (fun k : J₁ ↦ a k.1)
          (fun k : J₁ ↦ τ (ψ k.1) ((φ_Γ p.2 : Lˣ) : L))}.Finite := by
    intro J₁ hJ₁
    have hJ₁_card : 2 ≤ J₁.card := (Finset.mem_filter.mp hJ₁).2
    obtain ⟨k₁, hk₁, k₂, hk₂, hk_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < J₁.card)
    let k₁J : J₁ := ⟨k₁, hk₁⟩
    let k₂J : J₁ := ⟨k₂, hk₂⟩
    have hψ_ne : ψ k₁ ≠ ψ k₂ := fun heq ↦ hk_ne (hψ_inj heq)
    let Pset : Set (Projectivization L (J₁ → L)) :=
      {proj | ∃ (x : J₁ → L) (hx : x ≠ 0), proj = Projectivization.mk L x hx ∧
        (∀ k : J₁, ∃ s ∈ (S_L : Set (HeightOneSpectrum (𝓞 L))).unit L, (s : L) = x k) ∧
        TauCeti.IsNondegenerateHomogeneousSolution (fun k : J₁ ↦ a k.1) x}
    have hPset_fin : Pset.Finite :=
      _root_.NumberField.finite_projectivization_nondegenerateHomogeneousSolution_sUnits S_L
        (fun k : J₁ ↦ a k.1)
    let ratioOf : Projectivization L (J₁ → L) → L := fun proj ↦ proj.rep k₁J / proj.rep k₂J
    refine (hPset_fin.biUnion fun proj _ ↦
      finite_of_corvajaZannier_ratio hd F hF_deg halgΓ hδ₀ hδalg hε hsmall hih
        (ψ k₁) (ψ k₂) hψ_ne (ratioOf proj)).subset ?_
    rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt, hsol⟩
    let x : J₁ → L := fun k ↦ τ (ψ k.1) ((φ_Γ u : Lˣ) : L)
    have hx_ne : x ≠ 0 := fun h0 ↦
      (map_ne_zero_iff _ (τ (ψ k₁)).injective).mpr (φ_Γ u).ne_zero (congrFun h0 k₁J)
    have hproj_mem : Projectivization.mk L x hx_ne ∈ Pset :=
      ⟨x, hx_ne, rfl, fun k ↦ ⟨Units.map (τ (ψ k.1)).toMonoidHom (φ_Γ u),
        hS_Γ (φ_Γ u) ⟨u, rfl⟩ (τ (ψ k.1)), rfl⟩, hsol⟩
    refine Set.mem_iUnion₂.mpr ⟨Projectivization.mk L x hx_ne, hproj_mem,
      huF, hgt1, hnotpp, hpos, hlt, fun huF' ↦ ?_⟩
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L x hx_ne
    have hrep (k : J₁) : (Projectivization.mk L x hx_ne).rep k = (c : L) * x k := by
      simpa [Units.smul_def] using (congrFun hc k).symm
    have hxk₂_ne : x k₂J ≠ 0 :=
      (map_ne_zero_iff _ (τ (ψ k₂)).injective).mpr (φ_Γ u).ne_zero
    have hrel_x : x k₁J = ratioOf (Projectivization.mk L x hx_ne) * x k₂J := by
      simp only [ratioOf, hrep k₁J, hrep k₂J]
      rw [mul_div_mul_left _ _ c.ne_zero, div_mul_cancel₀ _ hxk₂_ne]
    have h1 : ψ k₁ ⟨((u : ℝˣ) : ℝ), huF'⟩ = x k₁J := by
      dsimp only [x, k₁J]
      rw [hφ_eq u huF', hτ_apply (ψ k₁) ⟨((u : ℝˣ) : ℝ), huF'⟩]
    have h2 : ψ k₂ ⟨((u : ℝˣ) : ℝ), huF'⟩ = x k₂J := by
      dsimp only [x, k₂J]
      rw [hφ_eq u huF', hτ_apply (ψ k₂) ⟨((u : ℝˣ) : ℝ), huF'⟩]
    rw [h1, h2]
    exact hrel_x
  refine (Subsets.finite_toSet.biUnion hpiece).subset ?_
  rintro ⟨q, u⟩ ⟨huF, hgt1, hnotpp, hpos, hlt, J, hJ_ne, hJ_sum⟩
  obtain ⟨J₁, hJ₁C, hJ₁min⟩ := Finset.exists_min_image
    (Finset.univ.powerset.filter fun J' ↦
      J'.Nonempty ∧ ∑ k ∈ J', a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) = 0) Finset.card
    ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ_ne, hJ_sum⟩⟩
  rcases Finset.mem_filter.mp hJ₁C with ⟨hJ₁U, hJ₁_ne, hJ₁_sum⟩
  have hJ₁_card : 2 ≤ J₁.card := by
    by_contra hlt_c
    obtain ⟨k₀, rfl⟩ :=
      Finset.card_eq_one.mp (by have := hJ₁_ne.card_pos; omega : J₁.card = 1)
    rw [Finset.sum_singleton] at hJ₁_sum
    exact mul_ne_zero (ha k₀)
      ((map_ne_zero_iff _ (τ (ψ k₀)).injective).mpr (φ_Γ u).ne_zero) hJ₁_sum
  have hJ₁_nondeg : TauCeti.IsNondegenerateHomogeneousSolution (fun k : J₁ ↦ a k.1)
      (fun k : J₁ ↦ τ (ψ k.1) ((φ_Γ u : Lˣ) : L)) :=
    TauCeti.isNondegenerateHomogeneousSolution_iff.mpr
      ⟨by rwa [Finset.sum_coe_sort J₁ (fun k ↦ a k * τ (ψ k) ((φ_Γ u : Lˣ) : L))],
       fun K hKne hKuniv hK0 ↦ by
        let K' : Finset (Fin m) := K.map (Function.Embedding.subtype _)
        have hK'_sub : K' ⊆ J₁ := fun k hk ↦ by
          rcases Finset.mem_map.mp hk with ⟨⟨k', hk'⟩, -, rfl⟩; exact hk'
        have hK'_ssub : K' ⊂ J₁ := Finset.ssubset_iff_subset_ne.mpr
          ⟨hK'_sub, fun heq ↦ hKuniv <| by
            ext ⟨k, hk⟩; simp only [Finset.mem_univ, iff_true]
            rcases Finset.mem_map.mp (heq ▸ hk : k ∈ K') with ⟨⟨k', hk'⟩, hmem, hkk⟩
            change k' = k at hkk; subst hkk; exact hmem⟩
        exact not_lt_of_ge (hJ₁min K' (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ K'), hKne.map,
            by simpa [K', Finset.sum_map] using hK0⟩)) (Finset.card_lt_card hK'_ssub)⟩
  exact Set.mem_iUnion₂.mpr ⟨J₁, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hJ₁U, hJ₁_card⟩),
    huF, hgt1, hnotpp, hpos, hlt, hJ₁_nondeg⟩

/-- Finiteness of Corvaja–Zannier pairs `(q, u)` satisfying a nondegenerate Galois linear-form
upper bound. -/
theorem finite_of_corvajaZannier_linearForm_bound {d : ℕ} (hd : 1 ≤ d)
    (F : _root_.IntermediateField ℚ ℝ)
    (L : _root_.IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {Γ : Subgroup ℝˣ} (φ_Γ : Γ →* Lˣ) (hΓ_L_fg : φ_Γ.range.FG)
    (hφ_inj : Function.Injective (fun u : Γ ↦ (⟨φ_Γ u, ⟨u, rfl⟩⟩ : φ_Γ.range)))
    (hH_L : ∀ u : Γ, _root_.NumberField.absMulHeight₁ ((φ_Γ u : Lˣ) : L) =
      _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ))
    (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L))
    {δ : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfixed_u : ∀ u : Γ,
      {q : ℤ |
        1 < |δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| ∧
        0 < _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) ∧
        _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) <
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
            |(q : ℝ)| ^ (-(d : ℝ) - ε)}.Finite)
    {m : ℕ} (hm : 1 ≤ m) (ψ : Fin m → (F →ₐ[ℚ] L))
    (a : Fin m → L) (ha : ∀ k, a k ≠ 0) {C : ℝ} (hC : 0 < C) :
    {p : ℤ × Γ |
      1 < |δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| ∧
      0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) ∧
      _root_.Real.distInt (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) <
        _root_.NumberField.absMulHeight₁ ((p.2 : ℝˣ) : ℝ) ^ (-ε) *
          |(p.1 : ℝ)| ^ (-(d : ℝ) - ε) ∧
      |(round (δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)) : ℝ) - δ * (p.1 : ℝ) * ((p.2 : ℝˣ) : ℝ)| =
        |(p.1 : ℝ)| *
          ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) : L) : ℂ)‖ ∧
      1 ≤ |(p.1 : ℝ)| * C *
        (⨆ k : Fin m, ‖((τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) : L) : ℂ)‖) ∧
      ∀ J : Finset (Fin m), J.Nonempty →
        ∑ k ∈ J, a k * τ (ψ k) ((φ_Γ p.2 : Lˣ) : L) ≠ 0}.Finite := by
  have : _root_.NumberField L := {}
  have hgal_lin : {u_L : φ_Γ.range |
      (∀ J : Finset (Fin m), J.Nonempty →
        ∑ k ∈ J, a k * τ (ψ k) ((u_L : Lˣ) : L) ≠ 0) ∧
      ‖∑ k : Fin m, ((a k * τ (ψ k) ((u_L : Lˣ) : L) : L) : ℂ)‖ ≤
        C * (⨆ k : Fin m, ‖((τ (ψ k) ((u_L : Lˣ) : L) : L) : ℂ)‖) *
          _root_.NumberField.absMulHeight₁ ((u_L : Lˣ) : L) ^ (-ε)}.Finite :=
    PaperLib.NumberField.finite_setOf_norm_sum_galois_le_const_mul L.val.toRingHom hm hΓ_L_fg
      (fun k ↦ τ (ψ k)) a ha hC hε
  have hU_fin :
      {u : Γ |
        ∃ q : ℤ,
          1 < |δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| ∧
          0 < _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) ∧
          _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) <
            _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
              |(q : ℝ)| ^ (-(d : ℝ) - ε) ∧
          |(round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℝ) - δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| =
            |(q : ℝ)| *
              ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ ∧
          1 ≤ |(q : ℝ)| * C *
            (⨆ k : Fin m, ‖((τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) ∧
          ∀ J : Finset (Fin m), J.Nonempty →
            ∑ k ∈ J, a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) ≠ 0}.Finite := by
    refine (hgal_lin.preimage hφ_inj.injOn).subset ?_
    rintro u ⟨q, hgt1, _, hlt, hdiff_eq, hsup_ge, hnd⟩
    refine ⟨hnd, ?_⟩
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
    have hq_pos : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq0)
    have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
    have hdist_lt : |(q : ℝ)| *
        ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ <
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
            |(q : ℝ)| ^ (-(d : ℝ) - ε) := by
      rw [← hdiff_eq, abs_sub_comm, ← _root_.Real.distInt_def]; exact hlt
    rw [hH_L u]
    have hinv_le : |(q : ℝ)|⁻¹ ≤ C *
        (⨆ k : Fin m, ‖((τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) := by
      rw [inv_le_iff_one_le_mul₀' hq_pos]; linarith
    have hq_exp : |(q : ℝ)| ^ (-(d : ℝ) - ε) ≤ |(q : ℝ)|⁻¹ := by
      calc |(q : ℝ)| ^ (-(d : ℝ) - ε)
          ≤ |(q : ℝ)| ^ (-1 : ℝ) :=
            _root_.Real.rpow_le_rpow_of_exponent_le hq_ge (by
              have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith)
        _ = |(q : ℝ)|⁻¹ := _root_.Real.rpow_neg_one _
    calc ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖
        = 1 * ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ :=
          (one_mul _).symm
      _ ≤ |(q : ℝ)| *
            ‖∑ k : Fin m, ((a k * τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hq_ge (norm_nonneg _)
      _ ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
            |(q : ℝ)| ^ (-(d : ℝ) - ε) := hdist_lt.le
      _ ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) * |(q : ℝ)|⁻¹ :=
          mul_le_mul_of_nonneg_left hq_exp
            (_root_.Real.rpow_nonneg
              (zero_le_one.trans (_root_.NumberField.one_le_absMulHeight₁ _)) _)
      _ ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
            (C * (⨆ k : Fin m, ‖((τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖)) :=
          mul_le_mul_of_nonneg_left hinv_le
            (_root_.Real.rpow_nonneg
              (zero_le_one.trans (_root_.NumberField.one_le_absMulHeight₁ _)) _)
      _ = C * (⨆ k : Fin m, ‖((τ (ψ k) ((φ_Γ u : Lˣ) : L) : L) : ℂ)‖) *
            _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) := by ring
  refine (hU_fin.biUnion (t := fun u : Γ ↦
    {p : ℤ × Γ | p.2 = u ∧
      1 < |δ * (p.1 : ℝ) * ((u : ℝˣ) : ℝ)| ∧
      0 < _root_.Real.distInt (δ * (p.1 : ℝ) * ((u : ℝˣ) : ℝ)) ∧
      _root_.Real.distInt (δ * (p.1 : ℝ) * ((u : ℝˣ) : ℝ)) <
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
          |(p.1 : ℝ)| ^ (-(d : ℝ) - ε)}) fun u _ ↦ ?_).subset ?_
  · exact ((hfixed_u u).image (fun q : ℤ ↦ (q, u))).subset
      fun ⟨q, u'⟩ ⟨hu_eq, h1, h2, h3⟩ ↦ ⟨q, ⟨h1, h2, h3⟩, Prod.ext rfl hu_eq.symm⟩
  · rintro ⟨q, u⟩ ⟨hgt1, hpos, hlt, hdiff_eq, hsup_ge, hnd⟩
    exact Set.mem_iUnion₂.mpr ⟨u, ⟨q, hgt1, hpos, hlt, hdiff_eq, hsup_ge, hnd⟩,
      rfl, hgt1, hpos, hlt⟩

private lemma corvajaZannier_approx_of_bounds {d M_exp : ℕ}
    {ε C_F H_u abs_q dist_val H_x num den : ℝ}
    (hε : 0 < ε) (hC_F_pos : 0 < C_F) (hH_ge : 1 ≤ H_u) (hq_ge : 1 ≤ abs_q)
    (hdist_nonneg : 0 ≤ dist_val) (hHx_pos : 0 < H_x)
    (hB : C_F ^ (2 * (ε / (2 * (M_exp : ℝ) + 2 * ((d + 1 : ℕ) : ℝ))) / ε) < H_u)
    (hlt : dist_val < H_u ^ (-ε) * abs_q ^ (-(d : ℝ) - ε))
    (hH_lower : H_x ≤ den)
    (hH_upper : H_x ≤ C_F * abs_q ^ (d + 1) * H_u ^ M_exp)
    (hnum_le : num ≤ dist_val * abs_q ^ d) :
    num / den ^ (d + 1) ≤
      H_x ^ (-((d + 1 : ℕ) : ℝ) - ε / (2 * (M_exp : ℝ) + 2 * ((d + 1 : ℕ) : ℝ))) := by
  let η : ℝ := ε / (2 * (M_exp : ℝ) + 2 * ((d + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η := by positivity
  have hq_pos : 0 < abs_q := zero_lt_one.trans_le hq_ge
  have hH_pos : 0 < H_u := zero_lt_one.trans_le hH_ge
  have hden_ge : H_x ^ (d + 1) ≤ den ^ (d + 1) := pow_le_pow_left₀ hHx_pos.le hH_lower (d + 1)
  have hpow_eta : H_x ^ η ≤ C_F ^ η * abs_q ^ (ε / 2) * H_u ^ (ε / 2) := by
    have h1 : H_x ^ η ≤ (C_F * abs_q ^ (d + 1) * H_u ^ M_exp) ^ η :=
      _root_.Real.rpow_le_rpow hHx_pos.le hH_upper hη_pos.le
    rw [_root_.Real.mul_rpow (by positivity) (by positivity),
      _root_.Real.mul_rpow hC_F_pos.le (by positivity),
      ← _root_.Real.rpow_natCast, ← _root_.Real.rpow_mul hq_pos.le,
      ← _root_.Real.rpow_natCast, ← _root_.Real.rpow_mul hH_pos.le] at h1
    have hq_e : abs_q ^ (((d + 1 : ℕ) : ℝ) * η) ≤ abs_q ^ (ε / 2) := by
      refine _root_.Real.rpow_le_rpow_of_exponent_le hq_ge ?_
      dsimp only [η]
      have hle : ((d + 1 : ℕ) : ℝ) ≤ (M_exp : ℝ) + ((d + 1 : ℕ) : ℝ) :=
        le_add_of_nonneg_left (Nat.cast_nonneg M_exp)
      have hne : (M_exp : ℝ) + ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc ((d + 1 : ℕ) : ℝ) * (ε / (2 * (M_exp : ℝ) + 2 * ((d + 1 : ℕ) : ℝ)))
          = (((d + 1 : ℕ) : ℝ) / ((M_exp : ℝ) + ((d + 1 : ℕ) : ℝ))) * (ε / 2) := by
            field_simp [hne]
        _ ≤ 1 * (ε / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hle) (half_pos hε).le
        _ = ε / 2 := one_mul _
    have hH_e : H_u ^ ((M_exp : ℝ) * η) ≤ H_u ^ (ε / 2) := by
      refine _root_.Real.rpow_le_rpow_of_exponent_le hH_ge ?_
      dsimp only [η]
      have hle : (M_exp : ℝ) ≤ (M_exp : ℝ) + ((d + 1 : ℕ) : ℝ) :=
        le_add_of_nonneg_right (Nat.cast_nonneg (d + 1))
      have hne : (M_exp : ℝ) + ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc (M_exp : ℝ) * (ε / (2 * (M_exp : ℝ) + 2 * ((d + 1 : ℕ) : ℝ)))
          = ((M_exp : ℝ) / ((M_exp : ℝ) + ((d + 1 : ℕ) : ℝ))) * (ε / 2) := by
            field_simp [hne]
        _ ≤ 1 * (ε / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hle) (half_pos hε).le
        _ = ε / 2 := one_mul _
    exact h1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hq_e (_root_.Real.rpow_nonneg hC_F_pos.le _))
      hH_e (_root_.Real.rpow_nonneg hH_pos.le _) (by positivity))
  have hCF_le : C_F ^ η ≤ (abs_q * H_u) ^ (ε / 2) := by
    have h1 : C_F ^ (2 * η / ε) < abs_q * H_u :=
      calc C_F ^ (2 * η / ε) = 1 * C_F ^ (2 * η / ε) := (one_mul _).symm
        _ ≤ abs_q * C_F ^ (2 * η / ε) :=
            mul_le_mul_of_nonneg_right hq_ge (_root_.Real.rpow_nonneg hC_F_pos.le _)
        _ < abs_q * H_u := mul_lt_mul_of_pos_left hB hq_pos
    have h2 : (C_F ^ (2 * η / ε)) ^ (ε / 2) ≤ (abs_q * H_u) ^ (ε / 2) :=
      _root_.Real.rpow_le_rpow (_root_.Real.rpow_nonneg hC_F_pos.le _) h1.le (half_pos hε).le
    have h3 : (C_F ^ (2 * η / ε)) ^ (ε / 2) = C_F ^ η := by
      rw [← _root_.Real.rpow_mul hC_F_pos.le]; congr 1; field_simp [hε.ne']
    rwa [← h3]
  have hnum_eta : dist_val * abs_q ^ d * H_x ^ η ≤ 1 := by
    have hq_cancel : abs_q ^ (-(d : ℝ) - ε) * abs_q ^ d * abs_q ^ (ε / 2) =
        abs_q ^ (-(ε / 2)) := by
      rw [← _root_.Real.rpow_natCast abs_q d, ← _root_.Real.rpow_add hq_pos,
        ← _root_.Real.rpow_add hq_pos]
      congr 1; ring
    have hH_cancel : H_u ^ (-ε) * H_u ^ (ε / 2) = H_u ^ (-(ε / 2)) := by
      rw [← _root_.Real.rpow_add hH_pos]; congr 1; ring
    calc dist_val * abs_q ^ d * H_x ^ η
        ≤ (H_u ^ (-ε) * abs_q ^ (-(d : ℝ) - ε)) * abs_q ^ d *
            (C_F ^ η * abs_q ^ (ε / 2) * H_u ^ (ε / 2)) := by gcongr
      _ = C_F ^ η * (H_u ^ (-ε) * H_u ^ (ε / 2)) *
            (abs_q ^ (-(d : ℝ) - ε) * abs_q ^ d * abs_q ^ (ε / 2)) := by ring
      _ = C_F ^ η * H_u ^ (-(ε / 2)) * abs_q ^ (-(ε / 2)) := by rw [hH_cancel, hq_cancel]
      _ = C_F ^ η * (abs_q * H_u) ^ (-(ε / 2)) := by
          rw [_root_.Real.mul_rpow hq_pos.le hH_pos.le]; ring
      _ ≤ (abs_q * H_u) ^ (ε / 2) * (abs_q * H_u) ^ (-(ε / 2)) :=
          mul_le_mul_of_nonneg_right hCF_le (_root_.Real.rpow_nonneg (by positivity) _)
      _ = 1 := by rw [← _root_.Real.rpow_add (by positivity), add_neg_cancel, _root_.Real.rpow_zero]
  calc num / den ^ (d + 1)
      ≤ (dist_val * abs_q ^ d) / H_x ^ (d + 1) :=
        div_le_div₀ (by positivity) hnum_le (pow_pos hHx_pos (d + 1)) hden_ge
    _ ≤ H_x ^ (-((d + 1 : ℕ) : ℝ) - η) := by
        rw [div_le_iff₀ (pow_pos hHx_pos (d + 1))]
        have hrew : H_x ^ (-((d + 1 : ℕ) : ℝ) - η) * H_x ^ (d + 1) = (H_x ^ η)⁻¹ := by
          rw [← _root_.Real.rpow_natCast H_x (d + 1), ← _root_.Real.rpow_add hHx_pos,
            show -((d + 1 : ℕ) : ℝ) - η + ((d + 1 : ℕ) : ℝ) = -η by ring,
            _root_.Real.rpow_neg hHx_pos.le]
        rw [hrew, inv_eq_one_div, le_div_iff₀ (_root_.Real.rpow_pos_of_pos hHx_pos η)]
        exact hnum_eta

private lemma corvajaZannier_norm_prod_one
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))] [DecidableEq (FinitePlace ℚ)]
    (F : _root_.IntermediateField ℚ ℝ) [_root_.NumberField F]
    (L : _root_.IntermediateField ℚ ℂ) [_root_.NumberField L]
    (S_L : Finset (HeightOneSpectrum (𝓞 L)))
    (hnorm_F : ∀ x : F, algebraMap ℚ L (Algebra.norm ℚ x) = ∏ ψ : F →ₐ[ℚ] L, ψ x)
    (u_F : F) (hu_F_ne : u_F ≠ 0)
    (hS_unit : ∀ ψ : F →ₐ[ℚ] L,
      Units.map ψ.toRingHom.toMonoidHom (Units.mk0 u_F hu_F_ne) ∈
        (S_L : Set (HeightOneSpectrum (𝓞 L))).unit L) :
    |(Algebra.norm ℚ u_F : ℝ)| *
      ∏ v ∈ (S_L.image (fun 𝔓 ↦ 𝔓.under (𝓞 ℚ))).image FinitePlace.mk,
        v (Algebra.norm ℚ u_F) = 1 := by
  let S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)) := S_L.image (fun 𝔓 ↦ 𝔓.under (𝓞 ℚ))
  have hnorm_ne : Algebra.norm ℚ u_F ≠ 0 := by
    intro h0
    have h1 : algebraMap ℚ L (Algebra.norm ℚ u_F) = 0 := by rw [h0, map_zero]
    rw [hnorm_F u_F, Finset.prod_eq_zero_iff] at h1
    rcases h1 with ⟨ψ, -, hψ0⟩
    exact hu_F_ne ((map_eq_zero_iff ψ ψ.injective).mp hψ0)
  have hu_mem : Units.mk0 (Algebra.norm ℚ u_F) hnorm_ne ∈
      (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
    rw [Set.mem_unit_iff_finitePlace]
    intro 𝔭 h𝔭
    obtain ⟨𝔓, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) 𝔭
    have h𝔓_notS : 𝔓 ∉ S_L := fun h ↦ h𝔭 (Finset.mem_image_of_mem _ h)
    have : (FinitePlace.mk 𝔓).LiesOver (FinitePlace.mk (𝔓.under (𝓞 ℚ))) :=
      (FinitePlace.mk_liesOver_mk_iff _ _).mpr inferInstance
    let w_𝔓 : AbsoluteValue L ℝ := (FinitePlace.mk 𝔓).relativeAbsValue ℚ
    rw [Units.val_mk0, ← FinitePlace.relativeAbsValue_algebraMap (FinitePlace.mk 𝔓)
      (FinitePlace.mk (𝔓.under (𝓞 ℚ))) (Algebra.norm ℚ u_F)]
    change w_𝔓 (algebraMap ℚ L (Algebra.norm ℚ u_F)) = 1
    rw [hnorm_F u_F, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun ψ _ ↦ ?_
    dsimp only [w_𝔓]
    rw [FinitePlace.relativeAbsValue_apply]
    have h2 : FinitePlace.mk 𝔓 (ψ u_F) = 1 :=
      (Set.mem_unit_iff_finitePlace _ _).mp (hS_unit ψ) 𝔓 h𝔓_notS
    rw [h2, _root_.Real.one_rpow]
  have hpf := _root_.NumberField.prod_abs_eq_one_of_mem_unit S₀ hu_mem
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one, Rat.infinitePlace_apply, Rat.cast_abs] at hpf
  have hfin_img : (∏ v ∈ S₀.image FinitePlace.mk, v (Algebra.norm ℚ u_F)) =
      ∏ 𝔭 ∈ S₀, FinitePlace.mk 𝔭 (Algebra.norm ℚ u_F) :=
    Finset.prod_image fun 𝔭₁ _ 𝔭₂ _ h ↦ FinitePlace.mk_eq_iff.mp h
  simpa [Units.val_mk0, S₀, hfin_img] using hpf

private lemma corvajaZannier_coord_height_le {ι : Type*} [Fintype ι]
    (L : _root_.IntermediateField ℚ ℂ) [_root_.NumberField L]
    (Sfin : Finset (FinitePlace ℚ)) {C_b C_M H_u : ℝ} (q : ℤ) (x_j : ℚ)
    (M_row e_u : ι → L)
    (hC_b_ge : 1 ≤ C_b) (hC_b_sum : ∑ k : ι, ‖((M_row k : L) : ℂ)‖ ≤ C_b)
    (hC_M_ge : 1 ≤ C_M) (hH_ge : 1 ≤ H_u) (hq_ge : 1 ≤ |(q : ℝ)|)
    (hx_eq : algebraMap ℚ L x_j = (q : L) * ∑ k : ι, M_row k * e_u k)
    (he_H : ∀ k : ι, _root_.NumberField.absMulHeight₁ (e_u k : L) = H_u)
    (hv_out : ∀ v ∉ Sfin, v x_j ≤ 1)
    (hv_in : ∀ v ∈ Sfin, v x_j ≤ C_M * H_u ^ Module.finrank ℚ L) :
    Height.mulHeight₁ x_j ≤
      (C_b * C_M ^ Sfin.card) * |(q : ℝ)| * H_u ^ (Module.finrank ℚ L * (Sfin.card + 1)) := by
  let D_L : ℕ := Module.finrank ℚ L
  have hDL_pos : 0 < D_L := Module.finrank_pos
  have hH_pos : 0 < H_u := zero_lt_one.trans_le hH_ge
  rw [_root_.NumberField.mulHeight₁_eq x_j]
  have hinf : (∏ w_inf : InfinitePlace ℚ, max (w_inf x_j) 1 ^ w_inf.mult) = max |(x_j : ℝ)| 1 := by
    rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
      pow_one, Rat.infinitePlace_apply, Rat.cast_abs]
  rw [hinf]
  have hfin_eq : (∏ᶠ v : FinitePlace ℚ, max (v x_j) 1) = ∏ v ∈ Sfin, max (v x_j) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    by_contra hvS
    exact hv (max_eq_right (hv_out v hvS))
  rw [hfin_eq]
  have hinf_le : max |(x_j : ℝ)| 1 ≤ C_b * |(q : ℝ)| * H_u ^ D_L := by
    have habs_x : |(x_j : ℝ)| ≤ C_b * |(q : ℝ)| * H_u ^ D_L := by
      have hC : ((x_j : ℝ) : ℂ) = (q : ℂ) * ∑ k : ι, ((M_row k : L) : ℂ) * ((e_u k : L) : ℂ) := by
        have h1 := congrArg L.val hx_eq
        change ((x_j : ℝ) : ℂ) = L.val ((q : L) * ∑ k : ι, M_row k * e_u k) at h1
        rw [h1, map_mul L.val, map_sum L.val, map_intCast]
        congr 1
      have hnorm_x : |(x_j : ℝ)| =
          |(q : ℝ)| * ‖∑ k : ι, ((M_row k : L) : ℂ) * ((e_u k : L) : ℂ)‖ := by
        have h := congrArg norm hC
        simpa [Complex.norm_real, _root_.Real.norm_eq_abs, norm_mul, Complex.norm_intCast] using h
      rw [hnorm_x]
      have he_norm (k : ι) : ‖((e_u k : L) : ℂ)‖ ≤ H_u ^ D_L := by
        let v₀ : InfinitePlace L := InfinitePlace.mk L.val.toRingHom
        have h1 : ‖((e_u k : L) : ℂ)‖ ≤ Height.mulHeight₁ (e_u k : L) :=
          (le_max_left _ _).trans (InfinitePlace.max_apply_one_le_mulHeight₁ v₀ (e_u k))
        have h2 : Height.mulHeight₁ (e_u k : L) = H_u ^ D_L := by
          have hpow := congrArg (fun x : ℝ ↦ x ^ D_L)
            (_root_.NumberField.absMulHeight₁_eq_rpow (e_u k))
          change _root_.NumberField.absMulHeight₁ (e_u k : L) ^ D_L =
            (Height.mulHeight₁ (e_u k : L) ^ (D_L : ℝ)⁻¹) ^ D_L at hpow
          rw [_root_.Real.rpow_inv_natCast_pow (Height.mulHeight₁_nonneg _) hDL_pos.ne',
            he_H k] at hpow
          exact hpow.symm
        exact h1.trans_eq h2
      have hsum_norm : ‖∑ k : ι, ((M_row k : L) : ℂ) * ((e_u k : L) : ℂ)‖ ≤ C_b * H_u ^ D_L :=
        calc ‖∑ k : ι, ((M_row k : L) : ℂ) * ((e_u k : L) : ℂ)‖
            ≤ ∑ k : ι, ‖((M_row k : L) : ℂ) * ((e_u k : L) : ℂ)‖ := norm_sum_le _ _
          _ = ∑ k : ι, ‖((M_row k : L) : ℂ)‖ * ‖((e_u k : L) : ℂ)‖ := by simp
          _ ≤ ∑ k : ι, ‖((M_row k : L) : ℂ)‖ * H_u ^ D_L :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (he_norm k) (norm_nonneg _)
          _ = (∑ k : ι, ‖((M_row k : L) : ℂ)‖) * H_u ^ D_L := (Finset.sum_mul _ _ _).symm
          _ ≤ C_b * H_u ^ D_L := mul_le_mul_of_nonneg_right hC_b_sum (pow_nonneg hH_pos.le D_L)
      calc |(q : ℝ)| * ‖∑ k : ι, ((M_row k : L) : ℂ) * ((e_u k : L) : ℂ)‖
          ≤ |(q : ℝ)| * (C_b * H_u ^ D_L) := mul_le_mul_of_nonneg_left hsum_norm (abs_nonneg _)
        _ = C_b * |(q : ℝ)| * H_u ^ D_L := by ring
    exact max_le habs_x (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC_b_ge hq_ge) (one_le_pow₀ hH_ge))
  have hfin_le : (∏ v ∈ Sfin, max (v x_j) 1) ≤ C_M ^ Sfin.card * H_u ^ (D_L * Sfin.card) :=
    calc (∏ v ∈ Sfin, max (v x_j) 1)
        ≤ ∏ _v ∈ Sfin, (C_M * H_u ^ D_L) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_right _ _))
            fun v hv ↦ max_le (hv_in v hv)
              (one_le_mul_of_one_le_of_one_le hC_M_ge (one_le_pow₀ hH_ge))
      _ = (C_M * H_u ^ D_L) ^ Sfin.card := Finset.prod_const _
      _ = C_M ^ Sfin.card * H_u ^ (D_L * Sfin.card) := by rw [mul_pow, ← pow_mul]
  calc max |(x_j : ℝ)| 1 * (∏ v ∈ Sfin, max (v x_j) 1)
      ≤ (C_b * |(q : ℝ)| * H_u ^ D_L) * (C_M ^ Sfin.card * H_u ^ (D_L * Sfin.card)) :=
        mul_le_mul hinf_le hfin_le
          (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_right _ _)) (by positivity)
    _ = (C_b * C_M ^ Sfin.card) * |(q : ℝ)| * H_u ^ (D_L * (Sfin.card + 1)) := by
        have hexp : H_u ^ D_L * H_u ^ (D_L * Sfin.card) = H_u ^ (D_L * (Sfin.card + 1)) := by
          rw [← pow_add, show D_L + D_L * Sfin.card = D_L * (Sfin.card + 1) by ring]
        linear_combination (C_b * C_M ^ Sfin.card * |(q : ℝ)|) * hexp

/-- Schmidt Subspace Theorem confinement for Corvaja–Zannier pairs: produces a height threshold `B`
and a finite family `T` of proper `ℚ`-subspaces of `Option ι_idx → ℚ` such that every pair
`(q, u)` satisfying the Corvaja–Zannier inequality either has `absMulHeight₁ u ≤ B` or has its
coordinate vector `(round(δ q u), coords_b(q u))` contained in some `W ∈ T`. -/
theorem exists_subspaces_finset_of_corvajaZannier {d : ℕ} (hd : 1 ≤ d)
    (F : _root_.IntermediateField ℚ ℝ) [_root_.NumberField F] (hF_deg : Module.finrank ℚ F = d)
    (L : _root_.IntermediateField ℚ ℂ) [_root_.NumberField L] [IsGalois ℚ L]
    (ι_F : F →ₐ[ℚ] L) (hι_F : ∀ x : F, ((ι_F x : L) : ℂ) = (x : ℝ))
    {δ : ℝ} (δ_L : L) (hδ_L_coe : ((δ_L : L) : ℂ) = (δ : ℝ))
    (S_L : Finset (HeightOneSpectrum (𝓞 L)))
    (e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] L))
    (M_inv : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 F))
      (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) L)
    (hnorm_F : ∀ x : F, algebraMap ℚ L (Algebra.norm ℚ x) = ∏ ψ : F →ₐ[ℚ] L, ψ x)
    (hcoord_F : ∀ y : F, ∀ j,
      algebraMap ℚ L ((_root_.NumberField.integralBasis F).repr y j) = ∑ k, M_inv j k * (e k) y)
    (hli_F : ∀ c : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → L,
      LinearIndependent L fun k : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦
        match k with
        | none => LinearMap.proj (R := L)
            (φ := fun _ : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦ L) none -
            ∑ j, c j • LinearMap.proj (R := L)
              (φ := fun _ : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦ L) (some j)
        | some i => ∑ j, ((e i) ((_root_.NumberField.integralBasis F) j)) •
            LinearMap.proj (R := L)
              (φ := fun _ : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦ L) (some j))
    (hS_M : ∀ j k, ∀ 𝔓 ∉ S_L, M_inv j k = 0 ∨ FinitePlace.mk 𝔓 (M_inv j k) = 1)
    {Γ : Subgroup ℝˣ}
    (hS_unit : ∀ u : Γ, ∀ huF : ((u : ℝˣ) : ℝ) ∈ F, ∀ ψ : F →ₐ[ℚ] L,
      Units.map ψ.toRingHom.toMonoidHom (Units.mk0 ⟨((u : ℝˣ) : ℝ), huF⟩
        (fun h0 ↦ (u : ℝˣ).ne_zero (congrArg Subtype.val h0))) ∈
        (S_L : Set (HeightOneSpectrum (𝓞 L))).unit L)
    (hconj_height : ∀ u : Γ, ∀ huF : ((u : ℝˣ) : ℝ) ∈ F, ∀ ψ : F →ₐ[ℚ] L,
      _root_.NumberField.absMulHeight₁ (ψ ⟨((u : ℝˣ) : ℝ), huF⟩ : L) =
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℝ) (T : Finset (_root_.Submodule ℚ (Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) → ℚ))),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ (q : ℤ) (u : Γ) (huF : ((u : ℝˣ) : ℝ) ∈ F),
        1 < |δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| →
        0 < _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) →
        _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) <
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (-ε) *
            |(q : ℝ)| ^ (-(d : ℝ) - ε) →
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ≤ B ∨
          ∃ W ∈ T, (fun k : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦
            match k with
            | none => (round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) : ℚ)
            | some j => (_root_.NumberField.integralBasis F).repr
                ((q : ℚ) • (⟨((u : ℝˣ) : ℝ), huF⟩ : F)) j) ∈ W := by
  let D_L : ℕ := Module.finrank ℚ L
  have hDL_pos : 0 < D_L := Module.finrank_pos
  let ι_idx := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b : Basis ι_idx ℚ F := _root_.NumberField.integralBasis F
  have hcard_idx : Fintype.card ι_idx = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, _root_.NumberField.RingOfIntegers.rank, hF_deg]
  let mkLform : (ι_idx → L) → Option ι_idx → Dual L (Option ι_idx → L) := fun c k ↦
    match k with
    | none => LinearMap.proj (R := L)
        (φ := fun _ : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦ L) none -
        ∑ j, c j • LinearMap.proj (R := L)
          (φ := fun _ : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦ L) (some j)
    | some i => ∑ j, ((e i) ((_root_.NumberField.integralBasis F) j)) •
        LinearMap.proj (R := L)
          (φ := fun _ : Option (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ↦ L) (some j)
  let LInf : Option ι_idx → Dual L (Option ι_idx → L) := mkLform (fun j ↦ δ_L * ι_F (b j))
  let LFin : Option ι_idx → Dual L (Option ι_idx → L) := mkLform 0
  have hLInf_li : LinearIndependent L LInf := by
    convert hli_F (fun j ↦ δ_L * ι_F (b j)) using 1
    funext k; cases k <;> rfl
  have hLFin_li : LinearIndependent L LFin := by
    convert hli_F 0 using 1
    funext k; cases k <;> rfl
  have hmk_none (c : ι_idx → L) (y : Option ι_idx → L) :
      mkLform c none y = y none - ∑ j : ι_idx, c j * y (some j) := by
    simp only [mkLform, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
  have hmk_some_apply (c : ι_idx → L) (i : ι_idx) (y : Option ι_idx → L) :
      mkLform c (some i) y = ∑ j : ι_idx, (e i) (b j) * y (some j) := by
    simp only [mkLform, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, b]
    rfl
  classical
  let S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)) := S_L.image (fun 𝔓 ↦ 𝔓.under (𝓞 ℚ))
  let Sfin : Finset (FinitePlace ℚ) := S₀.image FinitePlace.mk
  let 𝔓_of : FinitePlace ℚ → HeightOneSpectrum (𝓞 L) := fun v ↦
    (HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) v.maximalIdeal).choose
  have h𝔓_of (v : FinitePlace ℚ) : (𝔓_of v).under (𝓞 ℚ) = v.maximalIdeal :=
    (HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) v.maximalIdeal).choose_spec
  let wFin : FinitePlace ℚ → AbsoluteValue L ℝ := fun v ↦
    (FinitePlace.mk (𝔓_of v)).relativeAbsValue ℚ
  have hwFin_all (v : FinitePlace ℚ) : (wFin v).LiesOver v.1 := by
    have h1 : (FinitePlace.mk (𝔓_of v)).LiesOver (FinitePlace.mk ((𝔓_of v).under (𝓞 ℚ))) :=
      (FinitePlace.mk_liesOver_mk_iff _ _).mpr inferInstance
    have h2 : ((FinitePlace.mk (𝔓_of v)).relativeAbsValue ℚ).LiesOver
        (FinitePlace.mk ((𝔓_of v).under (𝓞 ℚ))).1 := inferInstance
    rwa [h𝔓_of v, v.mk_maximalIdeal] at h2
  let wInf : AbsoluteValue L ℝ := (InfinitePlace.mk L.val.toRingHom).1
  have hwInf_lies : wInf.LiesOver Rat.infinitePlace.1 :=
    ⟨AbsoluteValue.ext fun q ↦ by
      rw [AbsoluteValue.under_def, AbsoluteValue.comp_apply]
      change ‖((algebraMap ℚ L q : L) : ℂ)‖ = Rat.infinitePlace q
      rw [Rat.infinitePlace_apply, Rat.cast_abs]
      simp⟩
  let w : AbsoluteValue ℚ ℝ → AbsoluteValue L ℝ := fun v ↦
    if h : ∃ u : FinitePlace ℚ, u.1 = v then wFin h.choose else wInf
  have hwInf_eq : w Rat.infinitePlace.1 = wInf := by
    simp [w, show ¬ ∃ u : FinitePlace ℚ, u.1 = Rat.infinitePlace.1 from
      fun ⟨u, hu⟩ ↦ finitePlace_val_ne_infinitePlace u Rat.infinitePlace hu]
  have hwFin_val (u : FinitePlace ℚ) : w u.1 = wFin u := by
    have hex : ∃ u' : FinitePlace ℚ, u'.1 = u.1 := ⟨u, rfl⟩
    simp only [w, hex, dite_true, show hex.choose = u from Subtype.ext hex.choose_spec]
  have hwFin_eq (u : FinitePlace ℚ) : (w u.1).LiesOver u.1 := by
    rw [hwFin_val u]; exact hwFin_all u
  let Lform : AbsoluteValue ℚ ℝ → Option ι_idx → Dual L (Option ι_idx → L) := fun v ↦
    if v = Rat.infinitePlace.1 then LInf else LFin
  have hcard_opt : 2 ≤ Fintype.card (Option ι_idx) := by
    rw [Fintype.card_option, hcard_idx]
    omega
  let M_exp : ℕ := d + D_L * (Sfin.card + 1) * d
  have hM_exp_pos : 0 < M_exp := by positivity
  let η : ℝ := ε / (2 * (M_exp : ℝ) + 2 * (d + 1 : ℕ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨T, hT_prop, hT_cov⟩ := _root_.NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := L) (ι := Option ι_idx) hcard_opt {Rat.infinitePlace} Sfin w
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv, hwInf_eq]; exact hwInf_lies)
    (fun v _ ↦ hwFin_eq v) Lform
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv]
      have h1 : Lform Rat.infinitePlace.1 = LInf := ite_eq_left rfl
      rw [h1]
      exact hLInf_li)
    (fun v _ ↦ by
      have h1 : Lform v.1 = LFin :=
        ite_eq_right (finitePlace_val_ne_infinitePlace v Rat.infinitePlace)
      rw [h1]
      exact hLFin_li)
    hη_pos
  let C_b : ℝ := 1 + ∑ j : ι_idx, ‖((ι_F (b j) : L) : ℂ)‖ +
    ∑ j : ι_idx, ∑ k : ι_idx, ‖((M_inv j k : L) : ℂ)‖
  have hC_b_ge : 1 ≤ C_b := by
    have h1 : 0 ≤ ∑ j : ι_idx, ‖((ι_F (b j) : L) : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ j : ι_idx, ∑ k : ι_idx, ‖((M_inv j k : L) : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let C_M : ℝ := ∏ v ∈ Sfin, ∏ p : ι_idx × ι_idx, max 1 (w v.1 (M_inv p.1 p.2))
  have hC_M_ge : 1 ≤ C_M :=
    Finset.one_le_prod₀ fun _ _ ↦ Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _
  let C_F : ℝ := (|δ| + 1) * (C_b * C_M ^ Sfin.card) ^ d
  have hC_F_ge : 1 ≤ C_F := by
    have h1 : 1 ≤ |δ| + 1 := by linarith [abs_nonneg δ]
    have h2 : 1 ≤ (C_b * C_M ^ Sfin.card) ^ d :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC_b_ge (one_le_pow₀ hC_M_ge))
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hC_F_pos : 0 < C_F := zero_lt_one.trans_le hC_F_ge
  let B_step1 : ℝ := C_F ^ (2 * η / ε)
  refine ⟨B_step1, T, hT_prop, fun q u hu_in hgt1 hpos hlt ↦ ?_⟩
  by_cases hB : _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ≤ B_step1
  · exact Or.inl hB
  push Not at hB
  right
  let u_F : F := ⟨((u : ℝˣ) : ℝ), hu_in⟩
  have hu_F_ne : u_F ≠ 0 := fun h0 ↦ (u : ℝˣ).ne_zero (congrArg Subtype.val h0)
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hgt1; linarith
  have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
  have hH_ge : 1 ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) :=
    _root_.NumberField.one_le_absMulHeight₁ _
  have hH_pos : 0 < _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) := zero_lt_one.trans_le hH_ge
  let p : ℤ := round (δ * (q : ℝ) * ((u : ℝˣ) : ℝ))
  let x_vec : Option ι_idx → ℚ := fun k ↦
    match k with
    | none => (p : ℚ)
    | some j => b.repr ((q : ℚ) • u_F) j
  let x_L : Option ι_idx → L := fun k ↦ algebraMap ℚ L (x_vec k)
  have hx_vec_ne : x_vec ≠ 0 := by
    intro h0
    apply smul_ne_zero (Int.cast_ne_zero (α := ℚ).mpr hq0) hu_F_ne
    apply b.repr.injective
    ext j
    simpa [x_vec] using congrFun h0 (some j)
  have hv_int (v : FinitePlace ℚ) (z : ℤ) : v (z : ℚ) ≤ 1 := by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one]
      exact (v.add_le _ _).trans (max_le ih (by simp))
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
      exact (v.add_le _ _).trans (max_le ih (by simp))
  have hv_some (v : FinitePlace ℚ) (j : ι_idx) :
      v (x_vec (some j)) = (w v.1) ((q : L) * ∑ k : ι_idx, M_inv j k * (e k) u_F) := by
    have : (w v.1).LiesOver v.1 := hwFin_eq v
    change v.1 (x_vec (some j)) = _
    rw [← AbsoluteValue.LiesOver.apply_algebraMap v.1 (w := w v.1)]
    congr 1
    dsimp only [x_vec]
    rw [hcoord_F ((q : ℚ) • u_F) j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    simp only [map_intCast]
    ring
  have hw_e_le_H (v : FinitePlace ℚ) (k : ι_idx) :
      (w v.1) ((e k) u_F) ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := by
    rw [hwFin_val v]
    dsimp only [wFin]
    rw [FinitePlace.relativeAbsValue_apply]
    have hloc_pos : 0 < (FinitePlace.mk (𝔓_of v)).localDegree ℚ :=
      FinitePlace.localDegree_pos (K := ℚ) (FinitePlace.mk (𝔓_of v))
    let t_v : ℝ := ((FinitePlace.mk (𝔓_of v)).localDegree ℚ : ℝ)⁻¹
    have ht_pos : 0 < t_v := inv_pos.mpr (Nat.cast_pos.mpr hloc_pos)
    have ht_le_one : t_v ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hloc_pos.ne')
    have h1 : FinitePlace.mk (𝔓_of v) ((e k) u_F) ≤
        _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := by
      have h := PaperLib.NumberField.finitePlace_apply_le_absMulHeight₁_pow
        (FinitePlace.mk (𝔓_of v)) ((e k) u_F)
      rwa [hconj_height u hu_in (e k)] at h
    have hH_pow_ge : 1 ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := one_le_pow₀ hH_ge
    calc FinitePlace.mk (𝔓_of v) ((e k) u_F) ^ t_v
        ≤ (_root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L) ^ t_v :=
          _root_.Real.rpow_le_rpow (apply_nonneg _ _) h1 ht_pos.le
      _ ≤ (_root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L) ^ (1 : ℝ) :=
          _root_.Real.rpow_le_rpow_of_exponent_le hH_pow_ge ht_le_one
      _ = _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := _root_.Real.rpow_one _
  have hv_out_S (v : FinitePlace ℚ) (hv : v ∉ Sfin) (k : Option ι_idx) : v (x_vec k) ≤ 1 := by
    cases k with
    | none => exact hv_int v p
    | some j =>
      rw [hv_some v j]
      have h𝔓_notS : 𝔓_of v ∉ S_L := fun h ↦ hv (Finset.mem_image.mpr
        ⟨(𝔓_of v).under (𝓞 ℚ), Finset.mem_image_of_mem _ h, by rw [h𝔓_of v, v.mk_maximalIdeal]⟩)
      have hw_nonarch : IsNonarchimedean (w v.1) :=
        AbsoluteValue.isNonarchimedean_of_liesOver (u := v.1) v.add_le
      have hw_sum_le : ∀ s : Finset ι_idx, (w v.1) (∑ k ∈ s, M_inv j k * (e k) u_F) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [Finset.sum_insert hk]
          refine (hw_nonarch _ _).trans (max_le ?_ ih)
          rw [map_mul, hwFin_val v]
          dsimp only [wFin]
          rw [FinitePlace.relativeAbsValue_apply, FinitePlace.relativeAbsValue_apply]
          have he_one : FinitePlace.mk (𝔓_of v) ((e k) u_F) = 1 :=
            (Set.mem_unit_iff_finitePlace _ _).mp (hS_unit u hu_in (e k))
              (𝔓_of v) h𝔓_notS
          have hM_le : FinitePlace.mk (𝔓_of v) (M_inv j k) ≤ 1 := by
            rcases hS_M j k (𝔓_of v) h𝔓_notS with hM0 | hM1
            · simp [hM0]
            · exact hM1.le
          rw [he_one, _root_.Real.one_rpow, mul_one]
          exact _root_.Real.rpow_le_one (apply_nonneg _ _) hM_le (by positivity)
      rw [map_mul]
      have hw_q : (w v.1) (q : L) ≤ 1 := by
        have : (w v.1).LiesOver v.1 := hwFin_eq v
        have h1 := AbsoluteValue.LiesOver.apply_algebraMap v.1 (w := w v.1) (q : ℚ)
        simpa using h1.le.trans (hv_int v q)
      calc (w v.1) (q : L) * (w v.1) (∑ k : ι_idx, M_inv j k * (e k) u_F)
          ≤ 1 * 1 := mul_le_mul hw_q (hw_sum_le Finset.univ) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
  have hv_in_S (v : FinitePlace ℚ) (hv : v ∈ Sfin) (j : ι_idx) :
      v (x_vec (some j)) ≤ C_M * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := by
    rw [hv_some v j, map_mul]
    have hw_q : (w v.1) (q : L) ≤ 1 := by
      have : (w v.1).LiesOver v.1 := hwFin_eq v
      have h1 := AbsoluteValue.LiesOver.apply_algebraMap v.1 (w := w v.1) (q : ℚ)
      simpa using h1.le.trans (hv_int v q)
    have hw_nonarch : IsNonarchimedean (w v.1) :=
      AbsoluteValue.isNonarchimedean_of_liesOver (u := v.1) v.add_le
    have hw_sum_le : ∀ s : Finset ι_idx,
        (w v.1) (∑ k ∈ s, M_inv j k * (e k) u_F) ≤
          (∏ k ∈ s, max 1 (w v.1 (M_inv j k))) *
            _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, map_zero, Finset.prod_empty, one_mul]
        exact pow_nonneg hH_pos.le D_L
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.prod_insert hk]
        refine (hw_nonarch _ _).trans (max_le ?_ ?_)
        · rw [map_mul, mul_assoc]
          refine mul_le_mul (le_max_right _ _) ?_ (apply_nonneg _ _)
            (le_trans zero_le_one (le_max_left _ _))
          calc (w v.1) ((e k) u_F)
              ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := hw_e_le_H v k
            _ = 1 * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := (one_mul _).symm
            _ ≤ (∏ k' ∈ s, max 1 (w v.1 (M_inv j k'))) *
                  _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L :=
                mul_le_mul_of_nonneg_right
                  (Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _)
                  (pow_nonneg hH_pos.le D_L)
        · refine ih.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hH_pos.le D_L))
          exact le_mul_of_one_le_left
            (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
            (le_max_left _ _)
    have hprod_le_CM : (∏ k : ι_idx, max 1 (w v.1 (M_inv j k))) ≤ C_M := by
      have h1 : (∏ k : ι_idx, max 1 (w v.1 (M_inv j k))) ≤
          ∏ p : ι_idx × ι_idx, max 1 (w v.1 (M_inv p.1 p.2)) := by
        have hinj : Function.Injective (fun k : ι_idx ↦ (j, k)) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        have himg : (∏ k : ι_idx, max 1 (w v.1 (M_inv j k))) =
            ∏ p ∈ Finset.univ.image (fun k : ι_idx ↦ (j, k)), max 1 (w v.1 (M_inv p.1 p.2)) :=
          (Finset.prod_image (f := fun p : ι_idx × ι_idx ↦ max 1 (w v.1 (M_inv p.1 p.2)))
            (fun k₁ _ k₂ _ h ↦ hinj h)).symm
        rw [himg]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun p _ ↦ le_trans zero_le_one (le_max_left _ _))
          (fun p _ _ ↦ le_max_left _ _)
      have h2 : (∏ p : ι_idx × ι_idx, max 1 (w v.1 (M_inv p.1 p.2))) ≤ C_M := by
        dsimp only [C_M]
        rw [← Finset.mul_prod_erase _ _ hv]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
          (Finset.one_le_prod₀ fun _ _ ↦ Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _)
      exact h1.trans h2
    calc (w v.1) (q : L) * (w v.1) (∑ k : ι_idx, M_inv j k * (e k) u_F)
        ≤ 1 * ((∏ k : ι_idx, max 1 (w v.1 (M_inv j k))) *
            _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L) :=
          mul_le_mul hw_q (hw_sum_le Finset.univ) (apply_nonneg _ _) zero_le_one
      _ = (∏ k : ι_idx, max 1 (w v.1 (M_inv j k))) *
            _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L := one_mul _
      _ ≤ C_M * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ D_L :=
          mul_le_mul_of_nonneg_right hprod_le_CM (pow_nonneg hH_pos.le D_L)
  have hH_lower :
      Height.mulHeight x_vec ≤
        (⨆ k : Option ι_idx, Rat.infinitePlace (x_vec k)) *
          ∏ v ∈ Sfin, ⨆ k : Option ι_idx, v (x_vec k) := by
    rw [_root_.NumberField.mulHeight_eq hx_vec_ne]
    have hinf : (∏ w_inf : InfinitePlace ℚ, (⨆ k, w_inf (x_vec k)) ^ w_inf.mult) =
        ⨆ k : Option ι_idx, Rat.infinitePlace (x_vec k) := by
      rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
        pow_one]
    rw [hinf]
    refine mul_le_mul_of_nonneg_left ?_ (_root_.Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx_vec_ne
    have hfin_supp : Function.HasFiniteMulSupport (fun v : FinitePlace ℚ ↦ ⨆ k, v (x_vec k)) := by
      refine ((FinitePlace.hasFiniteMulSupport hk₀).union Sfin.finite_toSet).subset fun v hv ↦ ?_
      rw [Function.mem_mulSupport] at hv
      by_contra hnot
      rw [Set.mem_union, Function.mem_mulSupport, Finset.mem_coe, not_or, not_not] at hnot
      have hge1 : 1 ≤ ⨆ k : Option ι_idx, v (x_vec k) :=
        hnot.1 ▸ le_ciSup (f := fun k ↦ v (x_vec k)) (Finite.bddAbove_range _) k₀
      have hle1 : (⨆ k : Option ι_idx, v (x_vec k)) ≤ 1 := ciSup_le (hv_out_S v hnot.2)
      exact hv (le_antisymm hle1 hge1)
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦
      Finset.mem_union_right _ (hfin_supp.mem_toFinset.mpr hv)),
      ← Finset.prod_sdiff (Finset.subset_union_left (s₁ := Sfin) (s₂ := hfin_supp.toFinset)),
      mul_comm]
    refine mul_le_of_le_one_right
      (Finset.prod_nonneg fun _ _ ↦ _root_.Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (Finset.prod_le_one₀
        (fun _ _ ↦ _root_.Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) fun v hv ↦ ?_)
    exact ciSup_le (hv_out_S v (Finset.mem_sdiff.mp hv).2)
  have hH_upper :
      Height.mulHeight x_vec ≤
        C_F * |(q : ℝ)| ^ (d + 1) * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ M_exp := by
    have h1 : Height.mulHeight x_vec ≤ ∏ k : Option ι_idx, Height.mulHeight₁ (x_vec k) :=
      (Height.mulHeight_le_mulHeightAff x_vec).trans
        (Height.mulHeightAff_le_prod_mulHeight₁ x_vec)
    rw [Fintype.prod_option] at h1
    have hnone_le : Height.mulHeight₁ (x_vec none) ≤
        (|δ| + 1) * |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d := by
      have hp_max : Height.mulHeight₁ (x_vec none) ≤ max |(p : ℝ)| 1 := by
        simpa [x_vec] using Rat.mulHeight₁_intCast_div_le p one_ne_zero
      have hu_abs : |((u : ℝˣ) : ℝ)| ≤ _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d := by
        simpa [hF_deg] using PaperLib.IntermediateField.abs_le_absMulHeight₁_pow u_F
      have hp_abs : |(p : ℝ)| ≤ (|δ| + 1) * |(q : ℝ)| *
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d := by
        have hhalf := _root_.Real.distInt_le_half (δ * (q : ℝ) * ((u : ℝˣ) : ℝ))
        rw [_root_.Real.distInt_def] at hhalf
        have htri : |(p : ℝ)| ≤ |δ * (q : ℝ) * ((u : ℝˣ) : ℝ)| +
            |δ * (q : ℝ) * ((u : ℝˣ) : ℝ) - (p : ℝ)| := by
          have h := abs_add_le (δ * (q : ℝ) * ((u : ℝˣ) : ℝ))
            ((p : ℝ) - δ * (q : ℝ) * ((u : ℝˣ) : ℝ))
          rw [add_sub_cancel, abs_sub_comm] at h
          exact h
        rw [abs_mul, abs_mul] at htri
        have hprod : |δ| * |(q : ℝ)| * |((u : ℝˣ) : ℝ)| ≤
            |δ| * |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left hu_abs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h1_le : (1 : ℝ) ≤ |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d :=
          one_le_mul_of_one_le_of_one_le hq_ge (one_le_pow₀ hH_ge)
        calc |(p : ℝ)|
            ≤ |δ| * |(q : ℝ)| * |((u : ℝˣ) : ℝ)| +
                |δ * (q : ℝ) * ((u : ℝˣ) : ℝ) - (p : ℝ)| := htri
          _ ≤ |δ| * |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d + (1 / 2 : ℝ) :=
              add_le_add hprod hhalf
          _ ≤ |δ| * |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d +
                |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d :=
              add_le_add_right ((show (1 / 2 : ℝ) ≤ 1 by norm_num).trans h1_le) _
          _ = (|δ| + 1) * |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d := by ring
      have h1_le' : (1 : ℝ) ≤ (|δ| + 1) * |(q : ℝ)| *
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg δ)) hq_ge)
          (one_le_pow₀ hH_ge)
      exact hp_max.trans (max_le hp_abs h1_le')
    have hsome_le (j : ι_idx) : Height.mulHeight₁ (x_vec (some j)) ≤
        (C_b * C_M ^ Sfin.card) * |(q : ℝ)| *
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (D_L * (Sfin.card + 1)) := by
      have hC_b_sum : ∑ k : ι_idx, ‖((M_inv j k : L) : ℂ)‖ ≤ C_b := by
        have hle : ∑ k : ι_idx, ‖((M_inv j k : L) : ℂ)‖ ≤
            ∑ j' : ι_idx, ∑ k : ι_idx, ‖((M_inv j' k : L) : ℂ)‖ :=
          Finset.single_le_sum (f := fun j' ↦ ∑ k : ι_idx, ‖((M_inv j' k : L) : ℂ)‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        have h1 : 0 ≤ ∑ j' : ι_idx, ‖((ι_F (b j') : L) : ℂ)‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        exact hle.trans (le_add_of_nonneg_left (add_nonneg zero_le_one h1))
      have hx_eq : algebraMap ℚ L (x_vec (some j)) =
          (q : L) * ∑ k : ι_idx, M_inv j k * (e k) u_F := by
        dsimp only [x_vec]
        rw [hcoord_F ((q : ℚ) • u_F) j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Algebra.smul_def, map_mul (e k), AlgHom.commutes]
        simp only [map_intCast]
        ring
      exact corvajaZannier_coord_height_le L Sfin q (x_vec (some j)) (fun k ↦ M_inv j k)
        (fun k ↦ (e k) u_F) hC_b_ge hC_b_sum hC_M_ge hH_ge hq_ge hx_eq
        (fun k ↦ hconj_height u hu_in (e k)) (fun v hv ↦ hv_out_S v hv (some j))
        (fun v hv ↦ hv_in_S v hv j)
    have hprod_some : (∏ j : ι_idx, Height.mulHeight₁ (x_vec (some j))) ≤
        (C_b * C_M ^ Sfin.card) ^ d * |(q : ℝ)| ^ d *
          _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (D_L * (Sfin.card + 1) * d) := by
      calc (∏ j : ι_idx, Height.mulHeight₁ (x_vec (some j)))
          ≤ ∏ _j : ι_idx, ((C_b * C_M ^ Sfin.card) * |(q : ℝ)| *
              _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (D_L * (Sfin.card + 1))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Height.mulHeight₁_nonneg _) fun j _ ↦ hsome_le j
        _ = ((C_b * C_M ^ Sfin.card) * |(q : ℝ)| *
              _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (D_L * (Sfin.card + 1))) ^ d := by
            rw [Finset.prod_const, Finset.card_univ, hcard_idx]
        _ = (C_b * C_M ^ Sfin.card) ^ d * |(q : ℝ)| ^ d *
              _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (D_L * (Sfin.card + 1) * d) := by
            rw [mul_pow, mul_pow, ← pow_mul]
    calc Height.mulHeight x_vec
        ≤ Height.mulHeight₁ (x_vec none) * ∏ j : ι_idx, Height.mulHeight₁ (x_vec (some j)) := h1
      _ ≤ ((|δ| + 1) * |(q : ℝ)| * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ d) *
            ((C_b * C_M ^ Sfin.card) ^ d * |(q : ℝ)| ^ d *
              _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ (D_L * (Sfin.card + 1) * d)) :=
          mul_le_mul hnone_le hprod_some
            (Finset.prod_nonneg fun _ _ ↦ Height.mulHeight₁_nonneg _)
            (mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (abs_nonneg _))
              (pow_nonneg hH_pos.le d))
      _ = C_F * |(q : ℝ)| ^ (d + 1) * _root_.NumberField.absMulHeight₁ ((u : ℝˣ) : ℝ) ^ M_exp := by
          dsimp only [C_F, M_exp]
          rw [pow_succ', pow_add]
          ring
  have hnorm_prod_one :
      |(Algebra.norm ℚ u_F : ℝ)| * ∏ v ∈ Sfin, v (Algebra.norm ℚ u_F) = 1 :=
    corvajaZannier_norm_prod_one F L S_L hnorm_F u_F hu_F_ne (hS_unit u hu_in)
  have hsum_b : ∑ j : ι_idx, (x_vec (some j)) • b j = (q : ℚ) • u_F := b.sum_repr _
  have hmk_some (c : ι_idx → L) (i : ι_idx) :
      mkLform c (some i) x_L = (e i) ((q : ℚ) • u_F) := by
    rw [hmk_some_apply c i x_L]
    conv_rhs => rw [← hsum_b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul (e i), AlgHom.commutes]
    change (e i) (b j) * algebraMap ℚ L (x_vec (some j)) = _
    ring
  have hLInf_none : LInf none x_L = algebraMap ℚ L (p : ℚ) -
      ∑ j : ι_idx, (δ_L * ι_F (b j)) * algebraMap ℚ L (x_vec (some j)) := by
    simpa [LInf, x_L, x_vec] using hmk_none (fun j ↦ δ_L * ι_F (b j)) x_L
  have hLFin_none : LFin none x_L = algebraMap ℚ L (p : ℚ) := by
    simpa [LFin, x_L, x_vec] using hmk_none 0 x_L
  have hprod_e_u : ∏ i : ι_idx, (e i) u_F = algebraMap ℚ L (Algebra.norm ℚ u_F) := by
    rw [hnorm_F u_F]
    exact Fintype.prod_equiv e (fun i ↦ (e i) u_F) (fun ψ ↦ ψ u_F) fun _ ↦ rfl
  have hnum_le :
      (∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
          (∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L)) ^ v.mult) *
        (∏ v ∈ Sfin, ∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L)) ≤
        _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) * |(q : ℝ)| ^ d := by
    rw [Finset.prod_singleton, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
    have hLInf_eq : Lform Rat.infinitePlace.1 = LInf := ite_eq_left rfl
    rw [hLInf_eq, hwInf_eq, Fintype.prod_option]
    have hnone_inf : wInf (LInf none x_L) = _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) := by
      have hsum_L : ∑ j : ι_idx, (δ_L * ι_F (b j)) * algebraMap ℚ L (x_vec (some j)) =
          δ_L * ι_F ((q : ℚ) • u_F) := by
        have h1 := congrArg (fun z : F ↦ δ_L * ι_F z) hsum_b
        rw [map_sum, Finset.mul_sum] at h1
        have h2 : (∑ j : ι_idx, (δ_L * ι_F (b j)) * algebraMap ℚ L (x_vec (some j))) =
            ∑ j : ι_idx, δ_L * ι_F (x_vec (some j) • b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, map_mul ι_F, AlgHom.commutes]
          ring
        exact h2.trans h1
      change ‖((LInf none x_L : L) : ℂ)‖ = _
      have hval : ((LInf none x_L : L) : ℂ) =
          ((p : ℝ) : ℂ) - ((δ * (q : ℝ) * ((u : ℝˣ) : ℝ) : ℝ) : ℂ) := by
        change L.val (LInf none x_L) = _
        rw [hLInf_none, hsum_L, map_sub L.val, map_mul L.val]
        change ((p : ℝ) : ℂ) - ((δ_L : L) : ℂ) * ((ι_F ((q : ℚ) • u_F) : L) : ℂ) = _
        rw [hδ_L_coe, hι_F ((q : ℚ) • u_F)]
        have hqu : ((((q : ℚ) • u_F : F) : ℝ)) = (q : ℝ) * ((u : ℝˣ) : ℝ) := by
          change ((q : ℚ) : ℝ) * ((u : ℝˣ) : ℝ) = _
          simp
        rw [hqu, ← Complex.ofReal_mul, ← mul_assoc]
      rw [hval, ← Complex.ofReal_sub, Complex.norm_real, _root_.Real.norm_eq_abs, abs_sub_comm,
        _root_.Real.distInt_def]
    have hsome_inf (i : ι_idx) : wInf (LInf (some i) x_L) =
        |(q : ℝ)| * ‖(((e i) u_F : L) : ℂ)‖ := by
      have h1 : LInf (some i) x_L = (e i) ((q : ℚ) • u_F) :=
        hmk_some (fun j ↦ δ_L * ι_F (b j)) i
      change ‖L.val (LInf (some i) x_L)‖ = _
      rw [h1, Algebra.smul_def, map_mul (e i), AlgHom.commutes, map_mul L.val]
      have hqC : L.val (algebraMap ℚ L (q : ℚ)) = (q : ℂ) := by simp
      rw [hqC, norm_mul, Complex.norm_intCast]
      rfl
    have hprod_inf : (∏ i : ι_idx, wInf (LInf (some i) x_L)) =
        |(q : ℝ)| ^ d * |(Algebra.norm ℚ u_F : ℝ)| := by
      simp_rw [hsome_inf]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_idx]
      congr 1
      rw [← norm_prod]
      have h1 : ∏ i : ι_idx, L.val ((e i) u_F) = L.val (algebraMap ℚ L (Algebra.norm ℚ u_F)) := by
        rw [← _root_.map_prod L.val, hprod_e_u]
      change ‖∏ i : ι_idx, L.val ((e i) u_F)‖ = _
      rw [h1]
      have hnr : L.val (algebraMap ℚ L (Algebra.norm ℚ u_F)) = ((Algebra.norm ℚ u_F : ℝ) : ℂ) := by
        simp
      rw [hnr, Complex.norm_real, _root_.Real.norm_eq_abs]
    have hprod_fin : (∏ v ∈ Sfin, ∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L)) ≤
        ∏ v ∈ Sfin, v (Algebra.norm ℚ u_F) := by
      refine Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)
        fun v _ ↦ ?_
      have hLFin_eq : Lform v.1 = LFin :=
        ite_eq_right (finitePlace_val_ne_infinitePlace v Rat.infinitePlace)
      rw [hLFin_eq, Fintype.prod_option]
      have : (w v.1).LiesOver v.1 := hwFin_eq v
      have hnone_v : (w v.1) (LFin none x_L) ≤ 1 := by
        rw [hLFin_none, AbsoluteValue.LiesOver.apply_algebraMap v.1 (w := w v.1)]
        exact hv_int v p
      have hsome_v (i : ι_idx) : (w v.1) (LFin (some i) x_L) ≤ (w v.1) ((e i) u_F) := by
        have h1 : LFin (some i) x_L = (e i) ((q : ℚ) • u_F) := hmk_some 0 i
        rw [h1, Algebra.smul_def, map_mul (e i), AlgHom.commutes, map_mul (w v.1),
          AbsoluteValue.LiesOver.apply_algebraMap v.1 (w := w v.1) (q : ℚ)]
        exact mul_le_of_le_one_left (apply_nonneg _ _) (hv_int v q)
      have hprod_i : (∏ i : ι_idx, (w v.1) (LFin (some i) x_L)) ≤
          v (Algebra.norm ℚ u_F) := by
        calc (∏ i : ι_idx, (w v.1) (LFin (some i) x_L))
            ≤ ∏ i : ι_idx, (w v.1) ((e i) u_F) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ hsome_v i
          _ = (w v.1) (∏ i : ι_idx, (e i) u_F) := (AbsoluteValue.map_prod (w v.1) _ _).symm
          _ = (w v.1) (algebraMap ℚ L (Algebra.norm ℚ u_F)) := by rw [hprod_e_u]
          _ = v (Algebra.norm ℚ u_F) :=
              AbsoluteValue.LiesOver.apply_algebraMap v.1 (w := w v.1) _
      exact (mul_le_mul hnone_v hprod_i (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul _)
    rw [hnone_inf, hprod_inf]
    calc _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) *
          (|(q : ℝ)| ^ d * |(Algebra.norm ℚ u_F : ℝ)|) *
          (∏ v ∈ Sfin, ∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L))
        ≤ _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) *
            (|(q : ℝ)| ^ d * |(Algebra.norm ℚ u_F : ℝ)|) *
            (∏ v ∈ Sfin, v (Algebra.norm ℚ u_F)) :=
          mul_le_mul_of_nonneg_left hprod_fin
            (mul_nonneg hpos.le (mul_nonneg (pow_nonneg (abs_nonneg _) d) (abs_nonneg _)))
      _ = _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) * |(q : ℝ)| ^ d *
            (|(Algebra.norm ℚ u_F : ℝ)| * ∏ v ∈ Sfin, v (Algebra.norm ℚ u_F)) := by
          rw [mul_assoc (_root_.Real.distInt _), mul_assoc (|(q : ℝ)| ^ d),
            ← mul_assoc (_root_.Real.distInt _)]
      _ = _root_.Real.distInt (δ * (q : ℝ) * ((u : ℝˣ) : ℝ)) * |(q : ℝ)| ^ d := by
          rw [hnorm_prod_one, mul_one]
  have hHx_pos : 0 < Height.mulHeight x_vec := Height.mulHeight_pos x_vec
  have happrox : approxProd {Rat.infinitePlace} Sfin w Lform x_vec ≤
      Height.mulHeight x_vec ^ (-(Fintype.card (Option ι_idx) : ℝ) - η) := by
    rw [approxProd_def]
    have hcard_opt_eq : Fintype.card (Option ι_idx) = d + 1 := by
      rw [Fintype.card_option, hcard_idx]
    have hden :
        (∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
            ((⨆ k, v (x_vec k)) ^ Fintype.card (Option ι_idx)) ^ v.mult) *
          (∏ v ∈ Sfin, (⨆ k, v (x_vec k)) ^ Fintype.card (Option ι_idx)) =
          ((⨆ k, Rat.infinitePlace (x_vec k)) *
            ∏ v ∈ Sfin, ⨆ k, v (x_vec k)) ^ (d + 1) := by
      rw [Finset.prod_singleton, Rat.isReal_infinitePlace.mult_eq_one, pow_one,
        Finset.prod_pow, ← mul_pow, hcard_opt_eq]
    have hfrac :
        (∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
            (∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L) / ⨆ k, v (x_vec k)) ^ v.mult) *
          (∏ v ∈ Sfin, ∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L) / ⨆ k, v (x_vec k)) =
          ((∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
              (∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L)) ^ v.mult) *
            (∏ v ∈ Sfin, ∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L))) /
          ((∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
              ((⨆ k, v (x_vec k)) ^ Fintype.card (Option ι_idx)) ^ v.mult) *
            (∏ v ∈ Sfin, (⨆ k, v (x_vec k)) ^ Fintype.card (Option ι_idx))) := by
      simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_pow,
        div_mul_div_comm]
    change (∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
        (∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L) / ⨆ k, v (x_vec k)) ^ v.mult) *
      (∏ v ∈ Sfin, ∏ i : Option ι_idx, (w v.1) (Lform v.1 i x_L) / ⨆ k, v (x_vec k)) ≤ _
    rw [hfrac, hden, hcard_opt_eq]
    exact corvajaZannier_approx_of_bounds hε hC_F_pos hH_ge hq_ge hpos.le hHx_pos
      hB hlt hH_lower hH_upper hnum_le
  obtain ⟨W, hWT, hxW⟩ := hT_cov x_vec hx_vec_ne happrox
  refine ⟨W, hWT, ?_⟩
  convert hxW using 1
  funext k; cases k <;> rfl

end PaperLib.IntermediateField
