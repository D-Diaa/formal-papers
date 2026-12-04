/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicNormedModule
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Exact-Sequence Covolume Multiplicativity, Metric Scaling, and Direct Sums

This module defines the fundamental metric degree invariants of an adelic Hermitian lattice
$\overline{E} = (V, \Lambda, \{\lVert \cdot \rVert_w\}_{w \mid \infty})$ over a number field $K$:

* `HermitianLattice.chiHat E := -Real.log E.covolume` (arithmetic Euler characteristic),
* `HermitianLattice.arakelovDeg E := E.chiHat + E.rank * ((1 / 2 : ℝ) * Real.log |Δ_K|)`
  (Gillet–Soulé arithmetic degree),
* `HermitianLattice.muHat E := E.arakelovDeg / E.rank` (arithmetic slope),

and proves the three structural covolume transformation laws:

* **Exact-sequence multiplicativity**: `covolume_exact`, `chiHat_add`, and `arakelovDeg_add` for
  $0 \to \overline{E}_U \to \overline{E} \to \overline{E}/U \to 0$.
* **Placewise metric rescaling**: `covolume_scaleMetric`, `chiHat_scaleMetric`, and
  `arakelovDeg_scaleMetric`.
* **Orthogonal direct sums**: `covolume_orthSum`, `chiHat_orthSum`, and `arakelovDeg_orthSum`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muHat`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.archEmbedEquivRealLattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.latticeSplittingEquiv`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_exact`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_add`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_add`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_scaleMetric`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_scaleMetric`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_scaleMetric`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_orthSum`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_orthSum`, and
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_orthSum`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

noncomputable section

public section

open scoped Pointwise
open MeasureTheory Module NumberField NumberField.InfinitePlace

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section Definitions

variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- The arithmetic Euler characteristic $\widehat{\chi}(\overline{E}) := -\log
\mathrm{covol}(\overline{E})$ of an adelic Hermitian lattice $\overline{E}$. -/
noncomputable def chiHat (E : HermitianLattice K V) : ℝ :=
  -Real.log E.covolume

lemma chiHat_def (E : HermitianLattice K V) :
    E.chiHat = -Real.log E.covolume := by
  unfold chiHat; rfl

/-- The Gillet–Soulé arithmetic degree
$\widehat{\deg}(\overline{E}) := -\log \mathrm{covol}(\overline{E}) + \mathrm{rk}(\overline{E})\,
\frac{1}{2}\log\lvert \Delta_K \rvert$, normalized so that
$\widehat{\deg}(\mathcal{O}_K(D)) = \widehat{\deg}(D)$ and
$\widehat{\deg}(\overline{\mathcal{O}}_K) = 0$. -/
noncomputable def arakelovDeg (E : HermitianLattice K V) : ℝ :=
  E.chiHat + (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|)

lemma arakelovDeg_def (E : HermitianLattice K V) :
    E.arakelovDeg =
      E.chiHat + (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by
  unfold arakelovDeg; rfl

/-- The arithmetic slope $\widehat{\mu}(\overline{E}) := \widehat{\deg}(\overline{E}) /
\mathrm{rk}(\overline{E})$ (with totalized value $0$ in rank $0$). -/
noncomputable def muHat (E : HermitianLattice K V) : ℝ :=
  E.arakelovDeg / (E.rank : ℝ)

lemma muHat_def (E : HermitianLattice K V) :
    E.muHat = E.arakelovDeg / (E.rank : ℝ) := by
  unfold muHat; rfl

lemma chiHat_eq_arakelovDeg_sub (E : HermitianLattice K V) :
    E.chiHat =
      E.arakelovDeg - (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by
  rw [arakelovDeg_def]; ring

/-- Express covolume in terms of `chiHat`:
$\mathrm{covol}(\overline{E}) = \exp(-\widehat{\chi})$. -/
lemma covolume_eq_exp_neg_chiHat (E : HermitianLattice K V) :
    E.covolume = Real.exp (-E.chiHat) := by
  rw [chiHat_def, neg_neg, Real.exp_log E.covolume_pos]

/-- Express covolume in terms of `arakelovDeg` and discriminant $\Delta_K$. -/
lemma covolume_eq_exp_neg_arakelovDeg (E : HermitianLattice K V) :
    E.covolume =
      Real.exp (-E.arakelovDeg) * Real.sqrt |(NumberField.discr K : ℝ)| ^ E.rank := by
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  have hsqrt : Real.sqrt |(NumberField.discr K : ℝ)| ^ E.rank =
      Real.exp ((E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hΔ.le, Real.rpow_def_of_pos hΔ]
    congr 1; ring
  rw [covolume_eq_exp_neg_chiHat, hsqrt, ← Real.exp_add]
  congr 1; rw [arakelovDeg_def]; ring

@[simp] lemma rank_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).rank = E.rank := by
  rw [rank_def, rank_def, e.finrank_eq]

@[simp] lemma chiHat_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).chiHat = E.chiHat := by
  rw [chiHat_def, chiHat_def, covolume_comapEquiv]

@[simp] lemma arakelovDeg_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).arakelovDeg = E.arakelovDeg := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_comapEquiv, rank_comapEquiv]

@[simp] lemma muHat_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).muHat = E.muHat := by
  rw [muHat_def, muHat_def, arakelovDeg_comapEquiv, rank_comapEquiv]

lemma covolume_of_rank_zero (E : HermitianLattice K V) (h0 : E.rank = 0) :
    E.covolume = 1 := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [rank_def, Module.finrank_zero_iff] at h0
  have _ : Subsingleton (ambientArchSpace E.metric) :=
    ⟨fun x y ↦ ambientArchSpace.ext
      (funext fun w ↦ ArchRealFiber.ext (Subsingleton.elim _ _))
      (funext fun w ↦ WeightedComplexFiber.ext (Subsingleton.elim _ _))⟩
  have hbot : E.realLattice = ⊥ := Subsingleton.elim _ _
  have hb : Module.Basis (Fin 0) ℤ E.realLattice := Basis.empty _
  have hsq : E.covolume ^ 2 = 1 := by
    rw [covolume_def, ambientVolume_def, ZLattice.covolume_sq_eq_det_gram E.realLattice hb,
      Matrix.det_isEmpty]
  exact (pow_eq_one_iff_of_nonneg E.covolume_pos.le two_ne_zero).mp hsq

lemma chiHat_of_rank_zero (E : HermitianLattice K V) (h0 : E.rank = 0) :
    E.chiHat = 0 := by
  rw [chiHat_def, E.covolume_of_rank_zero h0, Real.log_one, neg_zero]

lemma arakelovDeg_of_rank_zero (E : HermitianLattice K V) (h0 : E.rank = 0) :
    E.arakelovDeg = 0 := by
  rw [arakelovDeg_def, E.chiHat_of_rank_zero h0, h0, Nat.cast_zero, zero_mul, add_zero]

lemma muHat_of_rank_zero (E : HermitianLattice K V) (h0 : E.rank = 0) :
    E.muHat = 0 := by
  rw [muHat_def, E.arakelovDeg_of_rank_zero h0, h0, Nat.cast_zero, div_zero]

lemma rank_mul_muHat (E : HermitianLattice K V) (hpos : 0 < E.rank) :
    (E.rank : ℝ) * E.muHat = E.arakelovDeg := by
  rw [muHat_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]

end Definitions

section ExactSequence

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Canonical $\mathbb{Z}$-linear isomorphism identifying `E.lattice` with `E.realLattice`. -/
noncomputable def archEmbedEquivRealLattice (E : HermitianLattice K V) :
    E.lattice ≃ₗ[ℤ] E.realLattice :=
  LinearEquiv.ofBijective
    ({ toFun := fun v ↦ ⟨E.archEmbed v.1, (E.mem_realLattice _).mpr ⟨v.1, v.2, rfl⟩⟩
       map_add' := fun u v ↦ Subtype.ext (E.archEmbed.map_add u.1 v.1)
       map_smul' := fun n v ↦ Subtype.ext (by
         rw [RingHom.id_apply]
         exact E.archEmbed.map_smul n v.1) } : E.lattice →ₗ[ℤ] E.realLattice)
    ⟨fun a b hab ↦ Subtype.ext (E.archEmbed_injective (congrArg Subtype.val hab)),
     fun ⟨x, hx⟩ ↦ by
       obtain ⟨v, hv, rfl⟩ := (E.mem_realLattice x).mp hx
       exact ⟨⟨v, hv⟩, rfl⟩⟩

@[simp]
lemma archEmbedEquivRealLattice_apply (E : HermitianLattice K V) (v : E.lattice) :
    (E.archEmbedEquivRealLattice v : ambientArchSpace E.metric) = E.archEmbed v.1 := by
  unfold archEmbedEquivRealLattice; rfl

/-- Canonical $\mathcal{O}_K$-linear splitting
$\Lambda_U \times \Lambda_{V/U} \xrightarrow{\sim} \Lambda$ induced by a lattice section. -/
noncomputable def latticeSplittingEquiv (E : HermitianLattice K V) (U : Submodule K V) :
    ((E.subspace U).lattice × (E.quotient U).lattice) ≃ₗ[𝓞 K] E.lattice :=
  let sec := Classical.choose (E.exists_section_quotient_lattice U)
  let hsec : ∀ q : (E.quotient U).lattice, U.mkQ (sec q : V) = (q : V ⧸ U) :=
    Classical.choose_spec (E.exists_section_quotient_lattice U)
  { toFun := fun p ↦ ⟨(p.1 : V) + (sec p.2 : V),
      E.lattice.add_mem ((E.mem_subspace_lattice U p.1.1).mp p.1.2) (sec p.2).2⟩
    invFun := fun v ↦
      (⟨⟨(v : V) - (sec ⟨U.mkQ v, (E.mem_quotient_lattice U _).mpr ⟨v, v.2, rfl⟩⟩ : V), by
          have hmk : U.mkQ ((v : V) - (sec ⟨U.mkQ v,
              (E.mem_quotient_lattice U _).mpr ⟨v, v.2, rfl⟩⟩ : V)) = 0 := by
            rw [map_sub, hsec]
            exact sub_self _
          exact (Submodule.Quotient.mk_eq_zero U).mp hmk⟩,
        (E.mem_subspace_lattice U _).mpr
          (E.lattice.sub_mem v.2
            (sec ⟨U.mkQ v, (E.mem_quotient_lattice U _).mpr ⟨v, v.2, rfl⟩⟩).2)⟩,
       ⟨U.mkQ v, (E.mem_quotient_lattice U _).mpr ⟨v, v.2, rfl⟩⟩)
    map_add' := fun a b ↦ Subtype.ext (by simp; abel)
    map_smul' := fun r a ↦ Subtype.ext (by simp)
    left_inv := fun ⟨u, q⟩ ↦ by
      have hq : U.mkQ ((u : V) + (sec q : V)) = (q : V ⧸ U) := by
        rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr u.1.2, zero_add,
          hsec]
      have hq' : (⟨U.mkQ ((u : V) + (sec q : V)),
          (E.mem_quotient_lattice U _).mpr
            ⟨_, E.lattice.add_mem ((E.mem_subspace_lattice U _).mp u.2) (sec q).2, rfl⟩⟩ :
          (E.quotient U).lattice) = q := Subtype.ext hq
      ext1
      · apply Subtype.ext; apply Subtype.ext
        change (u : V) + (sec q : V) - (sec _ : V) = (u : V)
        rw [hq', add_sub_cancel_right]
      · exact Subtype.ext hq
    right_inv := fun v ↦ Subtype.ext (by simp) }

/-- Coercion formula for `latticeSplittingEquiv` into the ambient $K$-vector space. -/
lemma coe_latticeSplittingEquiv_apply (E : HermitianLattice K V) (U : Submodule K V)
    (u : (E.subspace U).lattice) (q : (E.quotient U).lattice) :
    ((E.latticeSplittingEquiv U (u, q) : E.lattice) : V) =
      (u : V) + (Classical.choose (E.exists_section_quotient_lattice U) q : V) := by
  unfold latticeSplittingEquiv; rfl

private lemma innerProductCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩
  rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x)
  subst hfn
  rfl

private lemma core_inner_zero_left {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (y : F) : c.inner 0 y = 0 := by
  have h := c.smul_left 0 y 0
  rw [zero_smul, map_zero, zero_mul] at h
  exact h

private lemma core_inner_zero_right {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (x : F) : c.inner x 0 = 0 := by
  rw [← c.conj_inner_symm, core_inner_zero_left, map_zero]

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma quotientRealSub_eq (M : HermitianMetric K V) [FiniteDimensional K V]
    (U : Submodule K V) (w : {w : InfinitePlace K // w.IsReal}) :
    HermitianMetric.quotientRealSub M U w =
      (LinearMap.range (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype)).map
        (ArchRealFiber.linearEquiv M w).symm.toLinearMap := by
  let φ := w.1.embedding_of_isReal w.2
  let R₀ : Submodule ℝ (ArchRealFiber M w) :=
    (LinearMap.range (placeFiberMap φ U.subtype)).map
      (ArchRealFiber.linearEquiv M w).symm.toLinearMap
  have hz_mem : ∀ z : PlaceFiber φ U,
      (ArchRealFiber.linearEquiv M w).symm (placeFiberMap φ U.subtype z) ∈
        HermitianMetric.quotientRealSub M U w := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a u =>
      have h0 : HermitianMetric.quotientRealEquiv M U w (a ⊗ₜ[K] U.mkQ (u : V)) = 0 := by
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr u.2, TensorProduct.tmul_zero,
          map_zero]
      rw [HermitianMetric.quotientRealEquiv_tmul_mk] at h0
      rw [placeFiberMap_tmul, Submodule.subtype_apply, ArchRealFiber.linearEquiv_symm_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz₁ hz₂
  have hle : R₀ ≤ HermitianMetric.quotientRealSub M U w := by
    rintro x ⟨y, ⟨z, rfl⟩, rfl⟩
    exact hz_mem z
  let e_iso : (PlaceFiber φ V ⧸ LinearMap.range (placeFiberMap φ U.subtype)) ≃ₗ[ℝ]
      (ArchRealFiber M w ⧸ R₀) :=
    LinearEquiv.ofLinearMap
      ((LinearMap.range (placeFiberMap φ U.subtype)).mapQ R₀
        (ArchRealFiber.linearEquiv M w).symm.toLinearMap (Submodule.le_comap_map _ _))
      (R₀.mapQ (LinearMap.range (placeFiberMap φ U.subtype))
        (ArchRealFiber.linearEquiv M w).toLinearMap (by
          rintro _ ⟨x, hx, rfl⟩; simpa using hx))
      (by apply LinearMap.ext; intro q; induction q using Submodule.Quotient.induction_on with
          | H x =>
            rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
              ArchRealFiber.linearEquiv_symm_apply, ArchRealFiber.linearEquiv_apply]
            rfl)
      (by apply LinearMap.ext; intro q; induction q using Submodule.Quotient.induction_on with
          | H x =>
            rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
              ArchRealFiber.linearEquiv_apply, ArchRealFiber.linearEquiv_symm_apply]
            rfl)
  have hq1 : PlaceFiber φ (V ⧸ U) ≃ₗ[ℝ] (ArchRealFiber M w ⧸ R₀) :=
    (placeFiberQuotient φ U).trans e_iso
  have hq2 : PlaceFiber φ (V ⧸ U) ≃ₗ[ℝ]
      (ArchRealFiber M w ⧸ HermitianMetric.quotientRealSub M U w) :=
    HermitianMetric.quotientRealEquiv M U w
  have hfin_q : Module.finrank ℝ (ArchRealFiber M w ⧸ R₀) =
      Module.finrank ℝ (ArchRealFiber M w ⧸ HermitianMetric.quotientRealSub M U w) :=
    hq1.finrank_eq.symm.trans hq2.finrank_eq
  have h1 := Submodule.finrank_quotient_add_finrank R₀
  have h2 := Submodule.finrank_quotient_add_finrank (HermitianMetric.quotientRealSub M U w)
  have hfin_eq : Module.finrank ℝ R₀ =
      Module.finrank ℝ (HermitianMetric.quotientRealSub M U w) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma quotientComplexSub_eq (M : HermitianMetric K V) [FiniteDimensional K V]
    (U : Submodule K V) (w : {w : InfinitePlace K // w.IsComplex}) :
    HermitianMetric.quotientComplexSub M U w =
      (LinearMap.range (placeFiberMap w.1.embedding U.subtype)).map
        (ArchComplexFiber.linearEquiv M w).symm.toLinearMap := by
  let φ := w.1.embedding
  let C₀ : Submodule ℂ (ArchComplexFiber M w) :=
    (LinearMap.range (placeFiberMap φ U.subtype)).map
      (ArchComplexFiber.linearEquiv M w).symm.toLinearMap
  have hz_mem : ∀ z : PlaceFiber φ U,
      (ArchComplexFiber.linearEquiv M w).symm (placeFiberMap φ U.subtype z) ∈
        HermitianMetric.quotientComplexSub M U w := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a u =>
      have h0 : HermitianMetric.quotientComplexEquiv M U w (a ⊗ₜ[K] U.mkQ (u : V)) = 0 := by
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr u.2, TensorProduct.tmul_zero,
          map_zero]
      rw [HermitianMetric.quotientComplexEquiv_tmul_mk] at h0
      rw [placeFiberMap_tmul, Submodule.subtype_apply, ArchComplexFiber.linearEquiv_symm_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz₁ hz₂
  have hle : C₀ ≤ HermitianMetric.quotientComplexSub M U w := by
    rintro x ⟨y, ⟨z, rfl⟩, rfl⟩
    exact hz_mem z
  let e_iso : (PlaceFiber φ V ⧸ LinearMap.range (placeFiberMap φ U.subtype)) ≃ₗ[ℂ]
      (ArchComplexFiber M w ⧸ C₀) :=
    LinearEquiv.ofLinearMap
      ((LinearMap.range (placeFiberMap φ U.subtype)).mapQ C₀
        (ArchComplexFiber.linearEquiv M w).symm.toLinearMap (Submodule.le_comap_map _ _))
      (C₀.mapQ (LinearMap.range (placeFiberMap φ U.subtype))
        (ArchComplexFiber.linearEquiv M w).toLinearMap (by
          rintro _ ⟨x, hx, rfl⟩; simpa using hx))
      (by apply LinearMap.ext; intro q; induction q using Submodule.Quotient.induction_on with
          | H x =>
            rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
              ArchComplexFiber.linearEquiv_symm_apply, ArchComplexFiber.linearEquiv_apply]
            rfl)
      (by apply LinearMap.ext; intro q; induction q using Submodule.Quotient.induction_on with
          | H x =>
            rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
              ArchComplexFiber.linearEquiv_apply, ArchComplexFiber.linearEquiv_symm_apply]
            rfl)
  have hq1 : PlaceFiber φ (V ⧸ U) ≃ₗ[ℂ] (ArchComplexFiber M w ⧸ C₀) :=
    (placeFiberQuotient φ U).trans e_iso
  have hq2 : PlaceFiber φ (V ⧸ U) ≃ₗ[ℂ]
      (ArchComplexFiber M w ⧸ HermitianMetric.quotientComplexSub M U w) :=
    HermitianMetric.quotientComplexEquiv M U w
  have hfin_q : Module.finrank ℂ (ArchComplexFiber M w ⧸ C₀) =
      Module.finrank ℂ (ArchComplexFiber M w ⧸ HermitianMetric.quotientComplexSub M U w) :=
    hq1.finrank_eq.symm.trans hq2.finrank_eq
  have h1 := Submodule.finrank_quotient_add_finrank C₀
  have h2 := Submodule.finrank_quotient_add_finrank (HermitianMetric.quotientComplexSub M U w)
  have hfin_eq : Module.finrank ℂ C₀ =
      Module.finrank ℂ (HermitianMetric.quotientComplexSub M U w) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm

private noncomputable def subspaceArchProj (E : HermitianLattice K V) [FiniteDimensional K V]
    (U : Submodule K V) (z : ambientArchSpace E.metric) : ambientArchSpace E.metric :=
  ⟨fun w ↦ (HermitianMetric.quotientRealSub E.metric U w).starProjection (z.realPart w),
   fun w ↦
     let Sc := HermitianMetric.quotientComplexSub E.metric U w
     have _ : CompleteSpace Sc := FiniteDimensional.completeSpace ℂ _
     WeightedComplexFiber.of (M := E.metric) (w := w)
       ((Sc.starProjection (ArchComplexFiber.of (M := E.metric) (w := w)
         (z.complexPart w).val) : ArchComplexFiber E.metric w).val)⟩

private lemma subspaceArchIsometry_starProjection_eq (E : HermitianLattice K V)
    [FiniteDimensional K V] (U : Submodule K V) (z : ambientArchSpace E.metric) :
    let S := LinearMap.range (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap
    have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
    S.starProjection z = subspaceArchProj E U z := by
  classical
  dsimp only
  set S := LinearMap.range (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap
  let p := subspaceArchProj E U z
  have hp_mem : p ∈ S := by
    have hr : ∀ w : {w : InfinitePlace K // w.IsReal},
        ∃ y : PlaceFiber (w.1.embedding_of_isReal w.2) U,
          placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype y = (p.realPart w).val := by
      intro w
      let Sr := HermitianMetric.quotientRealSub E.metric U w
      let z_proj := p.realPart w
      have hmem : z_proj ∈ (LinearMap.range
          (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype)).map
          (ArchRealFiber.linearEquiv E.metric w).symm.toLinearMap := by
        rw [← quotientRealSub_eq]
        change Sr.starProjection (z.realPart w) ∈ Sr
        exact Sr.starProjection_apply_mem _
      obtain ⟨t, ht, hteq⟩ := Submodule.mem_map.mp hmem
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp ht
      refine ⟨y, ?_⟩
      have hval := congrArg ArchRealFiber.val hteq
      rw [LinearEquiv.coe_toLinearMap, ArchRealFiber.linearEquiv_symm_apply] at hval
      exact hy.trans hval
    have hc : ∀ w : {w : InfinitePlace K // w.IsComplex},
        ∃ y : PlaceFiber w.1.embedding U,
          placeFiberMap w.1.embedding U.subtype y = (p.complexPart w).val := by
      intro w
      let Sc := HermitianMetric.quotientComplexSub E.metric U w
      have _ : CompleteSpace Sc := FiniteDimensional.completeSpace ℂ _
      let z_proj := Sc.starProjection
        (ArchComplexFiber.of (M := E.metric) (w := w) (z.complexPart w).val)
      have hmem : z_proj ∈ (LinearMap.range (placeFiberMap w.1.embedding U.subtype)).map
          (ArchComplexFiber.linearEquiv E.metric w).symm.toLinearMap := by
        rw [← quotientComplexSub_eq]
        exact Sc.starProjection_apply_mem _
      obtain ⟨t, ht, hteq⟩ := Submodule.mem_map.mp hmem
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp ht
      refine ⟨y, ?_⟩
      have hval := congrArg ArchComplexFiber.val hteq
      rw [LinearEquiv.coe_toLinearMap, ArchComplexFiber.linearEquiv_symm_apply] at hval
      exact hy.trans hval
    choose yr hyr using hr
    choose yc hyc using hc
    refine ⟨⟨fun w ↦ ArchRealFiber.of (M := E.metric.subspace U) (w := w) (yr w),
      fun w ↦ WeightedComplexFiber.of (M := E.metric.subspace U) (w := w) (yc w)⟩, ?_⟩
    refine ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
      (funext fun w ↦ WeightedComplexFiber.ext ?_)
    · rw [LinearIsometry.coe_toLinearMap, HermitianMetric.subspaceArchIsometry_realPart]
      exact hyr w
    · rw [LinearIsometry.coe_toLinearMap, HermitianMetric.subspaceArchIsometry_complexPart]
      exact hyc w
  have hp_orth : z - p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro s ⟨y, rfl⟩
    rw [LinearIsometry.coe_toLinearMap, ambientArchSpace.inner_eq]
    have hreal : ∑ w : {w : InfinitePlace K // w.IsReal},
        inner ℝ ((HermitianMetric.subspaceArchIsometry E.metric U y).realPart w)
          ((z - p).realPart w) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      let Sr := HermitianMetric.quotientRealSub E.metric U w
      have hs_mem : (HermitianMetric.subspaceArchIsometry E.metric U y).realPart w ∈ Sr := by
        dsimp only [Sr]
        rw [quotientRealSub_eq, Submodule.mem_map]
        refine ⟨_, ⟨(y.realPart w).val, rfl⟩, ArchRealFiber.ext ?_⟩
        rw [LinearEquiv.coe_toLinearMap, ArchRealFiber.linearEquiv_symm_apply,
          HermitianMetric.subspaceArchIsometry_realPart]
      have hz_orth : z.realPart w - Sr.starProjection (z.realPart w) ∈ Srᗮ :=
        Sr.sub_starProjection_mem_orthogonal (z.realPart w)
      exact (Submodule.mem_orthogonal _ _).mp hz_orth _ hs_mem
    have hcplx : ∑ w : {w : InfinitePlace K // w.IsComplex},
        inner ℝ ((HermitianMetric.subspaceArchIsometry E.metric U y).complexPart w)
          ((z - p).complexPart w) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      let Sc := HermitianMetric.quotientComplexSub E.metric U w
      have _ : CompleteSpace Sc := FiniteDimensional.completeSpace ℂ _
      let s0 : ArchComplexFiber E.metric w :=
        ArchComplexFiber.of ((HermitianMetric.subspaceArchIsometry E.metric U y).complexPart w).val
      have hs_mem : s0 ∈ Sc := by
        dsimp only [Sc]
        rw [quotientComplexSub_eq, Submodule.mem_map]
        refine ⟨_, ⟨(y.complexPart w).val, rfl⟩, ArchComplexFiber.ext ?_⟩
        rw [LinearEquiv.coe_toLinearMap, ArchComplexFiber.linearEquiv_symm_apply]
        dsimp only [s0]
        rw [HermitianMetric.subspaceArchIsometry_complexPart]
      let z0 : ArchComplexFiber E.metric w := ArchComplexFiber.of (z.complexPart w).val
      have hz_orth : z0 - Sc.starProjection z0 ∈ Scᗮ :=
        Sc.sub_starProjection_mem_orthogonal z0
      have h0 : inner ℂ s0 (z0 - Sc.starProjection z0) = 0 :=
        (Submodule.mem_orthogonal _ _).mp hz_orth _ hs_mem
      change 2 * RCLike.re (inner ℂ s0 (ArchComplexFiber.of ((z - p).complexPart w).val)) = 0
      have hdiff : ArchComplexFiber.of ((z - p).complexPart w).val = z0 - Sc.starProjection z0 :=
        ArchComplexFiber.ext rfl
      rw [hdiff, h0, map_zero, mul_zero]
    rw [hreal, hcplx, add_zero]
  exact S.eq_starProjection_of_mem_orthogonal hp_mem hp_orth

private lemma quotient_archEmbed_inner_eq (E : HermitianLattice K V) [FiniteDimensional K V]
    (U : Submodule K V) (v₁ v₂ : V) :
    let S := LinearMap.range (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap
    have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
    inner ℝ (E.archEmbed v₁ - S.starProjection (E.archEmbed v₁))
        (E.archEmbed v₂ - S.starProjection (E.archEmbed v₂)) =
      inner ℝ ((E.quotient U).archEmbed (U.mkQ v₁)) ((E.quotient U).archEmbed (U.mkQ v₂)) := by
  classical
  dsimp only
  rw [subspaceArchIsometry_starProjection_eq E U (E.archEmbed v₁),
    subspaceArchIsometry_starProjection_eq E U (E.archEmbed v₂)]
  rw [ambientArchSpace.inner_eq, ambientArchSpace.inner_eq]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    (Finset.sum_congr rfl fun w _ ↦ ?_)
  · let Sr := HermitianMetric.quotientRealSub E.metric U w
    have _ : CompleteSpace Sr := FiniteDimensional.completeSpace ℝ _
    let x₁ : ArchRealFiber E.metric w := ArchRealFiber.of ((1 : _) ⊗ₜ[K] v₁)
    let x₂ : ArchRealFiber E.metric w := ArchRealFiber.of ((1 : _) ⊗ₜ[K] v₂)
    have hr1 : (E.archEmbed v₁ - subspaceArchProj E U (E.archEmbed v₁)).realPart w =
        x₁ - Sr.starProjection x₁ := by
      change (E.archEmbed v₁).realPart w -
          Sr.starProjection ((E.archEmbed v₁).realPart w) = x₁ - Sr.starProjection x₁
      rw [archEmbed_realPart]
    have hr2 : (E.archEmbed v₂ - subspaceArchProj E U (E.archEmbed v₂)).realPart w =
        x₂ - Sr.starProjection x₂ := by
      change (E.archEmbed v₂).realPart w -
          Sr.starProjection ((E.archEmbed v₂).realPart w) = x₂ - Sr.starProjection x₂
      rw [archEmbed_realPart]
    rw [hr1, hr2, archEmbed_realPart, archEmbed_realPart, ArchRealFiber.inner_of_eq,
      quotient_metric]
    change _ = ((E.metric.quotient U).realCore w).inner _ _
    rw [HermitianMetric.quotient_realCore_inner, HermitianMetric.quotientRealEquiv_tmul_mk,
      HermitianMetric.quotientRealEquiv_tmul_mk]
    have hq1 : Submodule.Quotient.mk (p := Sr) x₁ =
        Submodule.Quotient.mk (p := Sr) (x₁ - Sr.starProjection x₁) :=
      (Submodule.Quotient.eq Sr).mpr (by simp)
    have hq2 : Submodule.Quotient.mk (p := Sr) x₂ =
        Submodule.Quotient.mk (p := Sr) (x₂ - Sr.starProjection x₂) :=
      (Submodule.Quotient.eq Sr).mpr (by simp)
    change inner ℝ (x₁ - Sr.starProjection x₁) (x₂ - Sr.starProjection x₂) =
      inner ℝ (Sr.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sr) x₁))
        (Sr.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sr) x₂))
    rw [hq1, hq2,
      Submodule.quotientEquivOrthogonal_mk _ _ (Sr.sub_starProjection_mem_orthogonal x₁),
      Submodule.quotientEquivOrthogonal_mk _ _ (Sr.sub_starProjection_mem_orthogonal x₂)]
    rfl
  · let Sc := HermitianMetric.quotientComplexSub E.metric U w
    have _ : CompleteSpace Sc := FiniteDimensional.completeSpace ℂ _
    let x₁ : ArchComplexFiber E.metric w := ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v₁)
    let x₂ : ArchComplexFiber E.metric w := ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v₂)
    have hc1 : (E.archEmbed v₁ - subspaceArchProj E U (E.archEmbed v₁)).complexPart w =
        WeightedComplexFiber.of (x₁ - Sc.starProjection x₁).val := by
      apply WeightedComplexFiber.ext
      change ((E.archEmbed v₁).complexPart w).val -
          (Sc.starProjection (ArchComplexFiber.of (M := E.metric) (w := w)
            ((E.archEmbed v₁).complexPart w).val)).val = _
      rw [archEmbed_complexPart]
      rfl
    have hc2 : (E.archEmbed v₂ - subspaceArchProj E U (E.archEmbed v₂)).complexPart w =
        WeightedComplexFiber.of (x₂ - Sc.starProjection x₂).val := by
      apply WeightedComplexFiber.ext
      change ((E.archEmbed v₂).complexPart w).val -
          (Sc.starProjection (ArchComplexFiber.of (M := E.metric) (w := w)
            ((E.archEmbed v₂).complexPart w).val)).val = _
      rw [archEmbed_complexPart]
      rfl
    rw [hc1, hc2, archEmbed_complexPart, archEmbed_complexPart,
      WeightedComplexFiber.inner_of_eq, WeightedComplexFiber.inner_of_eq, quotient_metric]
    change 2 * RCLike.re (inner ℂ (x₁ - Sc.starProjection x₁) (x₂ - Sc.starProjection x₂)) =
      2 * RCLike.re (((E.metric.quotient U).complexCore w).inner _ _)
    rw [HermitianMetric.quotient_complexCore_inner, HermitianMetric.quotientComplexEquiv_tmul_mk,
      HermitianMetric.quotientComplexEquiv_tmul_mk]
    have hq1 : Submodule.Quotient.mk (p := Sc) x₁ =
        Submodule.Quotient.mk (p := Sc) (x₁ - Sc.starProjection x₁) :=
      (Submodule.Quotient.eq Sc).mpr (by simp)
    have hq2 : Submodule.Quotient.mk (p := Sc) x₂ =
        Submodule.Quotient.mk (p := Sc) (x₂ - Sc.starProjection x₂) :=
      (Submodule.Quotient.eq Sc).mpr (by simp)
    change 2 * RCLike.re (inner ℂ (x₁ - Sc.starProjection x₁) (x₂ - Sc.starProjection x₂)) =
      2 * RCLike.re (inner ℂ (Sc.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sc) x₁))
        (Sc.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sc) x₂)))
    rw [hq1, hq2,
      Submodule.quotientEquivOrthogonal_mk _ _ (Sc.sub_starProjection_mem_orthogonal x₁),
      Submodule.quotientEquivOrthogonal_mk _ _ (Sc.sub_starProjection_mem_orthogonal x₂)]
    rfl

/-- **Exact-sequence multiplicativity of covolume**: for every $K$-subspace $U \subseteq V$,
$\mathrm{covol}(\overline{E}) = \mathrm{covol}(\overline{E}_U) \cdot
\mathrm{covol}(\overline{E}/U)$. -/
theorem covolume_exact (E : HermitianLattice K V) (U : Submodule K V) :
    E.covolume = (E.subspace U).covolume * (E.quotient U).covolume := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let _ : Module.Free ℤ (E.subspace U).realLattice := inferInstance
  let _ : Module.Free ℤ (E.quotient U).realLattice := inferInstance
  let bUr := Free.chooseBasis ℤ (E.subspace U).realLattice
  let bQr := Free.chooseBasis ℤ (E.quotient U).realLattice
  let bU := bUr.map (archEmbedEquivRealLattice (E.subspace U)).symm
  let bQ := bQr.map (archEmbedEquivRealLattice (E.quotient U)).symm
  let ιU := Free.ChooseBasisIndex ℤ (E.subspace U).realLattice
  let ιQ := Free.ChooseBasisIndex ℤ (E.quotient U).realLattice
  have _ : Fintype ιU := inferInstance
  have _ : Fintype ιQ := inferInstance
  let e_split := latticeSplittingEquiv E U
  let sec := Classical.choose (E.exists_section_quotient_lattice U)
  let bL : Basis (ιU ⊕ ιQ) ℤ E.lattice := (bU.prod bQ).map (e_split.restrictScalars ℤ)
  let bE : Basis (ιU ⊕ ιQ) ℤ E.realLattice := bL.map (archEmbedEquivRealLattice E)
  let S := LinearMap.range (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap
  have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
  let u : ιU → ambientArchSpace E.metric := fun i ↦ E.archEmbed (bU i : V)
  let x : ιQ → ambientArchSpace E.metric := fun j ↦ E.archEmbed (sec (bQ j) : V)
  have hbE_eq : (fun k ↦ (bE k : ambientArchSpace E.metric)) = Sum.elim u x := by
    ext1 k
    rcases k with i | j
    · rw [show bE (Sum.inl i) = archEmbedEquivRealLattice E (e_split (bU i, 0)) by
          simp [bE, bL, e_split],
        archEmbedEquivRealLattice_apply, coe_latticeSplittingEquiv_apply]
      simp [u]
    · rw [show bE (Sum.inr j) = archEmbedEquivRealLattice E (e_split (0, bQ j)) by
          simp [bE, bL, e_split],
        archEmbedEquivRealLattice_apply, coe_latticeSplittingEquiv_apply]
      simp [sec, x]
  have hu_mem : ∀ i, u i ∈ S := fun i ↦ by
    refine ⟨cast (congrArg ambientArchSpace (subspace_metric E U))
      ((E.subspace U).archEmbed (bU i)), ?_⟩
    exact E.archEmbed_subspace U (bU i)
  let f_span : Basis ιU ℝ (ambientArchSpace (E.subspace U).metric) :=
    bUr.ofZLatticeBasis ℝ (E.subspace U).realLattice
  let f_cast : ambientArchSpace (E.subspace U).metric ≃ₗᵢ[ℝ]
      ambientArchSpace (E.metric.subspace U) :=
    { toLinearEquiv := LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) (subspace_metric E U)
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
          ambientArchSpace.norm_sq_eq]
        congr 1
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
            RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq,
            ambientArchSpace.linearEquivCast_realPart (subspace_metric E U)]
          let v0 := (z.realPart w).val
          change ((E.metric.subspace U).realCore w).inner v0 v0 =
            ((E.subspace U).metric.realCore w).inner v0 v0
          rw [← subspace_metric]
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [WeightedComplexFiber.norm_of_sq_eq, WeightedComplexFiber.norm_of_sq_eq,
            norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
            ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq,
            ambientArchSpace.linearEquivCast_complexPart (subspace_metric E U)]
          let v0 := (z.complexPart w).val
          change 2 * RCLike.re (((E.metric.subspace U).complexCore w).inner v0 v0) =
            2 * RCLike.re (((E.subspace U).metric.complexCore w).inner v0 v0)
          rw [← subspace_metric] }
  let iso_map : ambientArchSpace (E.subspace U).metric →ₗ[ℝ] S :=
    ((HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap.comp
      f_cast.toLinearEquiv.toLinearMap).codRestrict S fun y ↦ ⟨f_cast y, rfl⟩
  have hiso_bij : Function.Bijective iso_map := by
    constructor
    · intro a b hab
      apply f_cast.injective
      apply (HermitianMetric.subspaceArchIsometry E.metric U).injective
      exact congrArg Subtype.val hab
    · rintro ⟨_, ⟨y, rfl⟩⟩
      exact ⟨f_cast.symm y, Subtype.ext (congrArg (HermitianMetric.subspaceArchIsometry E.metric U)
        (f_cast.apply_symm_apply y))⟩
  let f_iso : ambientArchSpace (E.subspace U).metric ≃ₗᵢ[ℝ] S :=
    { toLinearEquiv := LinearEquiv.ofBijective iso_map hiso_bij
      norm_map' := fun z ↦ by
        change ‖HermitianMetric.subspaceArchIsometry E.metric U (f_cast z)‖ = ‖z‖
        rw [(HermitianMetric.subspaceArchIsometry E.metric U).norm_map, f_cast.norm_map] }
  let bS : Basis ιU ℝ S := f_span.map f_iso.toLinearEquiv
  have hbS_apply : ∀ i, (bS i : ambientArchSpace E.metric) = u i := fun i ↦ by
    change (HermitianMetric.subspaceArchIsometry E.metric U (f_cast (f_span i)) :
        ambientArchSpace E.metric) = u i
    have hf : f_span i = (bUr i : ambientArchSpace (E.subspace U).metric) :=
      bUr.ofZLatticeBasis_apply ℝ (E.subspace U).realLattice i
    have heq : (bUr i : ambientArchSpace (E.subspace U).metric) =
        (E.subspace U).archEmbed (bU i : U) :=
      (congrArg Subtype.val
        ((archEmbedEquivRealLattice (E.subspace U)).apply_symm_apply (bUr i))).symm
    rw [hf, heq]
    have hcast_eq : f_cast ((E.subspace U).archEmbed (bU i : U)) =
        cast (congrArg ambientArchSpace (subspace_metric E U))
          ((E.subspace U).archEmbed (bU i : U)) := by
      refine ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
        (funext fun w ↦ WeightedComplexFiber.ext ?_)
      · change ((f_cast.toLinearEquiv ((E.subspace U).archEmbed (bU i : U))).realPart w).val = _
        rw [show f_cast.toLinearEquiv = LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
            (subspace_metric E U) from rfl,
          ambientArchSpace.linearEquivCast_realPart (subspace_metric E U),
          ambientArchSpace.cast_realPart (subspace_metric E U)]
      · change ((f_cast.toLinearEquiv ((E.subspace U).archEmbed (bU i : U))).complexPart w).val = _
        rw [show f_cast.toLinearEquiv = LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
            (subspace_metric E U) from rfl,
          ambientArchSpace.linearEquivCast_complexPart (subspace_metric E U),
          ambientArchSpace.cast_complexPart (subspace_metric E U)]
    change HermitianMetric.subspaceArchIsometry E.metric U
      (f_cast ((E.subspace U).archEmbed (bU i : U))) = _
    rw [hcast_eq]
    exact E.archEmbed_subspace U (bU i)
  let w : ιQ → ambientArchSpace E.metric := fun j ↦ x j - S.starProjection (x j)
  let C : Matrix ιU ιQ ℝ :=
    fun i j ↦ bS.repr ⟨S.starProjection (x j), S.starProjection_apply_mem _⟩ i
  have hx_eq : ∀ j, x j = (∑ i, C i j • u i) + w j := fun j ↦ by
    have hv : (S.starProjection (x j) : ambientArchSpace E.metric) = ∑ i, C i j • u i := by
      have hr := (bS.sum_repr ⟨S.starProjection (x j), S.starProjection_apply_mem _⟩).symm
      have hr' := congrArg Subtype.val hr
      rw [Submodule.coe_sum] at hr'
      refine hr'.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [SetLike.val_smul, hbS_apply i]
    rw [← hv, add_sub_cancel]
  let T : Matrix (ιU ⊕ ιQ) (ιU ⊕ ιQ) ℝ :=
    Matrix.fromBlocks (1 : Matrix ιU ιU ℝ) C (0 : Matrix ιQ ιU ℝ) (1 : Matrix ιQ ιQ ℝ)
  have hgram_eq : Matrix.gram ℝ (Sum.elim u x) =
      T.transpose * Matrix.gram ℝ (Sum.elim u w) * T := by
    ext k l
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have helim : ∀ m, Sum.elim u x m = ∑ a, T a m • Sum.elim u w a := fun m ↦ by
      rcases m with i | j
      · rw [Fintype.sum_sum_type]
        simp [T, Matrix.one_apply]
      · rw [Fintype.sum_sum_type]
        simp [T, Matrix.one_apply, hx_eq j]
    rw [helim k, helim l, sum_inner]
    simp_rw [inner_sum, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hT_det : T.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have huw_orth : ∀ i j, inner ℝ (u i) (w j) = 0 := fun i j ↦ by
    have hw_orth : w j ∈ Sᗮ := S.sub_starProjection_mem_orthogonal (x j)
    exact (Submodule.mem_orthogonal _ _).mp hw_orth (u i) (hu_mem i)
  have hgram_uw : Matrix.gram ℝ (Sum.elim u w) =
      Matrix.fromBlocks (Matrix.gram ℝ u) 0 0 (Matrix.gram ℝ w) := by
    ext k l
    rcases k with i₁ | j₁ <;> rcases l with i₂ | j₂
    · simp [Matrix.gram_apply]
    · simp [Matrix.gram_apply, huw_orth i₁ j₂]
    · simp only [Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      exact (real_inner_comm _ _).trans (huw_orth i₂ j₁)
    · simp [Matrix.gram_apply]
  have hdet_E : E.covolume ^ 2 = (Matrix.gram ℝ u).det * (Matrix.gram ℝ w).det := by
    rw [covolume_def, ambientVolume_def, ZLattice.covolume_sq_eq_det_gram E.realLattice bE,
      hbE_eq, hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT_det, hgram_uw,
      Matrix.det_fromBlocks_zero₂₁, one_mul, mul_one]
  have hdet_U : (E.subspace U).covolume ^ 2 = (Matrix.gram ℝ u).det := by
    rw [covolume_def, ambientVolume_def,
      ZLattice.covolume_sq_eq_det_gram (E.subspace U).realLattice bUr]
    congr 1; ext i₁ i₂
    rw [Matrix.gram_apply, Matrix.gram_apply,
      ← bUr.ofZLatticeBasis_apply ℝ (E.subspace U).realLattice i₁,
      ← bUr.ofZLatticeBasis_apply ℝ (E.subspace U).realLattice i₂,
      ← hbS_apply i₁, ← hbS_apply i₂]
    change inner ℝ (f_span i₁) (f_span i₂) =
      inner ℝ (f_iso (f_span i₁) : ambientArchSpace E.metric)
        (f_iso (f_span i₂) : ambientArchSpace E.metric)
    exact (f_iso.inner_map_map _ _).symm
  have hdet_Q : (E.quotient U).covolume ^ 2 = (Matrix.gram ℝ w).det := by
    rw [covolume_def, ambientVolume_def,
      ZLattice.covolume_sq_eq_det_gram (E.quotient U).realLattice bQr]
    congr 1; ext j₁ j₂
    rw [Matrix.gram_apply, Matrix.gram_apply]
    have h1 : (bQr j₁ : ambientArchSpace (E.quotient U).metric) =
        (E.quotient U).archEmbed (U.mkQ (sec (bQ j₁) : V)) := by
      have hb : (bQr j₁ : ambientArchSpace (E.quotient U).metric) =
          (E.quotient U).archEmbed (bQ j₁) :=
        (congrArg Subtype.val ((archEmbedEquivRealLattice (E.quotient U)).apply_symm_apply _)).symm
      rw [hb]; congr 1
      exact (Classical.choose_spec (E.exists_section_quotient_lattice U) (bQ j₁)).symm
    have h2 : (bQr j₂ : ambientArchSpace (E.quotient U).metric) =
        (E.quotient U).archEmbed (U.mkQ (sec (bQ j₂) : V)) := by
      have hb : (bQr j₂ : ambientArchSpace (E.quotient U).metric) =
          (E.quotient U).archEmbed (bQ j₂) :=
        (congrArg Subtype.val ((archEmbedEquivRealLattice (E.quotient U)).apply_symm_apply _)).symm
      rw [hb]; congr 1
      exact (Classical.choose_spec (E.exists_section_quotient_lattice U) (bQ j₂)).symm
    rw [h1, h2]
    exact (quotient_archEmbed_inner_eq E U (sec (bQ j₁) : V) (sec (bQ j₂) : V)).symm
  have hsq : E.covolume ^ 2 = ((E.subspace U).covolume * (E.quotient U).covolume) ^ 2 := by
    rw [mul_pow, hdet_E, hdet_U, hdet_Q]
  exact (sq_eq_sq₀ E.covolume_pos.le
    (mul_pos (E.subspace U).covolume_pos (E.quotient U).covolume_pos).le).mp hsq

/-- Exact-sequence additivity of $\widehat{\chi}$:
$\widehat{\chi}(\overline{E}) = \widehat{\chi}(\overline{E}_U) + \widehat{\chi}(\overline{E}/U)$. -/
theorem chiHat_add (E : HermitianLattice K V) (U : Submodule K V) :
    E.chiHat = (E.subspace U).chiHat + (E.quotient U).chiHat := by
  rw [chiHat_def, chiHat_def, chiHat_def, covolume_exact E U,
    Real.log_mul (E.subspace U).covolume_pos.ne' (E.quotient U).covolume_pos.ne']
  ring

/-- Exact-sequence additivity of the Gillet–Soulé arithmetic degree:
$\widehat{\deg}(\overline{E}) = \widehat{\deg}(\overline{E}_U) + \widehat{\deg}(\overline{E}/U)$. -/
theorem arakelovDeg_add (E : HermitianLattice K V) (U : Submodule K V) :
    E.arakelovDeg = (E.subspace U).arakelovDeg + (E.quotient U).arakelovDeg := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [arakelovDeg_def, arakelovDeg_def, arakelovDeg_def, chiHat_add E U,
    rank_def, rank_def, rank_def]
  have hrk : Module.finrank K U + Module.finrank K (V ⧸ U) = Module.finrank K V := by
    rw [add_comm]; exact Submodule.finrank_quotient_add_finrank U
  rw [← hrk, Nat.cast_add]; ring

end ExactSequence

section MetricScaling

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Scaling the archimedean norm at each infinite place `w` by `r w > 0` scales covolume by
$\prod_w r(w)^{n_w \mathrm{rk}(E)}$. -/
theorem covolume_scaleMetric (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) :
    (E.scaleMetric r hr).covolume =
      (∏ w : InfinitePlace K, r w ^ (w.mult * E.rank)) * E.covolume := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let Ψ : ambientArchSpace (E.scaleMetric r hr).metric ≃ₗᵢ[ℝ] ambientArchSpace E.metric :=
    { toFun := fun z ↦
        ⟨fun w ↦ ArchRealFiber.of (M := E.metric) (w := w) (r w.1 • (z.realPart w).val),
         fun w ↦ WeightedComplexFiber.of (M := E.metric) (w := w)
           (((r w.1 : ℝ) : ℂ) • (z.complexPart w).val)⟩
      invFun := fun z ↦
        ⟨fun w ↦ ArchRealFiber.of (M := (E.scaleMetric r hr).metric) (w := w)
           ((r w.1)⁻¹ • (z.realPart w).val),
         fun w ↦ WeightedComplexFiber.of (M := (E.scaleMetric r hr).metric) (w := w)
           ((((r w.1)⁻¹ : ℝ) : ℂ) • (z.complexPart w).val)⟩
      map_add' := fun x y ↦ ambientArchSpace.ext
        (funext fun w ↦ ArchRealFiber.ext (smul_add _ _ _))
        (funext fun w ↦ WeightedComplexFiber.ext (smul_add _ _ _))
      map_smul' := fun c x ↦ ambientArchSpace.ext
        (funext fun w ↦ ArchRealFiber.ext (smul_comm _ _ _))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          change ((r w.1 : ℝ) : ℂ) • ((c : ℂ) • (x.complexPart w).val) =
            (c : ℂ) • (((r w.1 : ℝ) : ℂ) • (x.complexPart w).val)
          exact smul_comm _ _ _))
      left_inv := fun x ↦ ambientArchSpace.ext
        (funext fun w ↦ ArchRealFiber.ext (by simp [(hr w.1).ne']))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          let vc : PlaceFiber w.1.embedding V := (x.complexPart w).val
          change (((r w.1)⁻¹ : ℝ) : ℂ) • (((r w.1 : ℝ) : ℂ) • vc) = vc
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hr w.1).ne',
            Complex.ofReal_one, one_smul]))
      right_inv := fun y ↦ ambientArchSpace.ext
        (funext fun w ↦ ArchRealFiber.ext (by simp [(hr w.1).ne']))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          let vc : PlaceFiber w.1.embedding V := (y.complexPart w).val
          change ((r w.1 : ℝ) : ℂ) • ((((r w.1)⁻¹ : ℝ) : ℂ) • vc) = vc
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hr w.1).ne',
            Complex.ofReal_one, one_smul]))
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
          ambientArchSpace.norm_sq_eq]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
          (Finset.sum_congr rfl fun w _ ↦ ?_)
        · rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
            RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq]
          let vr : PlaceFiber (w.1.embedding_of_isReal w.2) V := (x.realPart w).val
          change (E.metric.realCore w).inner (r w.1 • vr) (r w.1 • vr) =
            ((E.scaleMetric r hr).metric.realCore w).inner vr vr
          have hmul : (E.metric.realCore w).inner (r w.1 • vr) (r w.1 • vr) =
              r w.1 ^ 2 * (E.metric.realCore w).inner vr vr := by
            let _ : NormedAddCommGroup (PlaceFiber (w.1.embedding_of_isReal w.2) V) :=
              (E.metric.realCore w).toNormedAddCommGroup
            let _ : InnerProductSpace ℝ (PlaceFiber (w.1.embedding_of_isReal w.2) V) :=
              InnerProductSpace.ofCore (E.metric.realCore w).toCore
            change inner ℝ (r w.1 • vr) (r w.1 • vr) = r w.1 ^ 2 * inner ℝ vr vr
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
          rw [scaleMetric_metric, HermitianMetric.scale_realCore_inner, hmul]
        · rw [WeightedComplexFiber.norm_of_sq_eq, WeightedComplexFiber.norm_of_sq_eq,
            norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
            ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
          let vc : PlaceFiber w.1.embedding V := (x.complexPart w).val
          change 2 * RCLike.re ((E.metric.complexCore w).inner (((r w.1 : ℝ) : ℂ) • vc)
              (((r w.1 : ℝ) : ℂ) • vc)) =
            2 * RCLike.re (((E.scaleMetric r hr).metric.complexCore w).inner vc vc)
          have hmul : (E.metric.complexCore w).inner (((r w.1 : ℝ) : ℂ) • vc)
              (((r w.1 : ℝ) : ℂ) • vc) =
              (((r w.1 ^ 2 : ℝ) : ℂ)) * (E.metric.complexCore w).inner vc vc := by
            let _ : NormedAddCommGroup (PlaceFiber w.1.embedding V) :=
              (E.metric.complexCore w).toNormedAddCommGroup
            let _ : InnerProductSpace ℂ (PlaceFiber w.1.embedding V) :=
              InnerProductSpace.ofCore (E.metric.complexCore w).toCore
            change inner ℂ (((r w.1 : ℝ) : ℂ) • vc) (((r w.1 : ℝ) : ℂ) • vc) =
              ((r w.1 ^ 2 : ℝ) : ℂ) * inner ℂ vc vc
            rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          rw [scaleMetric_metric, HermitianMetric.scale_complexCore_inner, hmul] }
  let D_lin : ambientArchSpace E.metric ≃ₗ[ℝ] ambientArchSpace E.metric :=
    { toFun := fun z ↦ ⟨fun w ↦ r w.1 • z.realPart w, fun w ↦ r w.1 • z.complexPart w⟩
      invFun := fun z ↦
        ⟨fun w ↦ (r w.1)⁻¹ • z.realPart w, fun w ↦ (r w.1)⁻¹ • z.complexPart w⟩
      map_add' := fun x y ↦ ambientArchSpace.ext
        (funext fun w ↦ smul_add _ _ _) (funext fun w ↦ smul_add _ _ _)
      map_smul' := fun c x ↦ ambientArchSpace.ext
        (funext fun w ↦ by
          change r w.1 • (c • x.realPart w) = c • (r w.1 • x.realPart w)
          exact smul_comm _ _ _)
        (funext fun w ↦ by
          change r w.1 • (c • x.complexPart w) = c • (r w.1 • x.complexPart w)
          exact smul_comm _ _ _)
      left_inv := fun x ↦ ambientArchSpace.ext
        (funext fun w ↦ by simp [(hr w.1).ne']) (funext fun w ↦ by simp [(hr w.1).ne'])
      right_inv := fun y ↦ ambientArchSpace.ext
        (funext fun w ↦ by simp [(hr w.1).ne']) (funext fun w ↦ by simp [(hr w.1).ne']) }
  let D : ambientArchSpace E.metric ≃L[ℝ] ambientArchSpace E.metric :=
    { toLinearEquiv := D_lin
      continuous_toFun := D_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := D_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hlat_comap : (E.scaleMetric r hr).realLattice =
      ZLattice.comap ℝ (ZLattice.comap ℝ E.realLattice D.symm.toLinearMap)
        Ψ.toContinuousLinearEquiv.toLinearMap := by
    ext z
    rw [mem_realLattice, ← SetLike.mem_coe, ZLattice.coe_comap, ZLattice.coe_comap,
      Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, mem_realLattice]
    simp only [scaleMetric_lattice]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, hv, ?_⟩
      refine ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
        (funext fun w ↦ WeightedComplexFiber.ext ?_)
      · change ((E.archEmbed v).realPart w).val =
          (r w.1)⁻¹ • (r w.1 • (((E.scaleMetric r hr).archEmbed v).realPart w).val)
        rw [archEmbed_realPart, archEmbed_realPart, inv_smul_smul₀ (hr w.1).ne']
      · change ((E.archEmbed v).complexPart w).val =
          ((r w.1)⁻¹ : ℝ) • (((r w.1 : ℝ) : ℂ) •
            (((E.scaleMetric r hr).archEmbed v).complexPart w).val)
        rw [archEmbed_complexPart, archEmbed_complexPart]
        change (1 : ScalarLift _) ⊗ₜ[K] v =
          ((r w.1)⁻¹ : ℝ) • (((r w.1 : ℝ) : ℂ) • ((1 : ScalarLift _) ⊗ₜ[K] v))
        rw [← algebraMap_smul ℂ (r w.1)⁻¹, Complex.coe_algebraMap, smul_smul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (hr w.1).ne', Complex.ofReal_one, one_smul]
    · rintro ⟨v, hv, heq⟩
      refine ⟨v, hv, ?_⟩
      apply Ψ.injective
      have heq' : Ψ z = D (E.archEmbed v) := D.symm_apply_eq.mp heq.symm
      refine (ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
        (funext fun w ↦ WeightedComplexFiber.ext ?_)).trans heq'.symm
      · change r w.1 • (((E.scaleMetric r hr).archEmbed v).realPart w).val =
          r w.1 • ((E.archEmbed v).realPart w).val
        rw [archEmbed_realPart, archEmbed_realPart]
      · change ((r w.1 : ℝ) : ℂ) • (((E.scaleMetric r hr).archEmbed v).complexPart w).val =
          r w.1 • ((E.archEmbed v).complexPart w).val
        rw [archEmbed_complexPart, archEmbed_complexPart]
        change ((r w.1 : ℝ) : ℂ) • ((1 : ScalarLift _) ⊗ₜ[K] v) =
          r w.1 • ((1 : ScalarLift _) ⊗ₜ[K] v)
        rw [← algebraMap_smul ℂ (r w.1), Complex.coe_algebraMap]
  have hdet_D : |D.toLinearMap.det| = ∏ w : InfinitePlace K, r w ^ (w.mult * E.rank) := by
    have _ : Fintype {w : InfinitePlace K // w.IsReal} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    have _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    let e0 : ambientArchSpace E.metric ≃ₗ[ℝ]
        ((w : {w : InfinitePlace K // w.IsReal}) → ArchRealFiber E.metric w) ×
        ((w : {w : InfinitePlace K // w.IsComplex}) → WeightedComplexFiber E.metric w) :=
      { toFun := fun z ↦ (z.realPart, z.complexPart), invFun := fun p ↦ ⟨p.1, p.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let br := fun w : {w : InfinitePlace K // w.IsReal} ↦
      Free.chooseBasis ℝ (ArchRealFiber E.metric w)
    let bc := fun w : {w : InfinitePlace K // w.IsComplex} ↦
      Free.chooseBasis ℝ (WeightedComplexFiber E.metric w)
    let b_tot := ((Pi.basis br).prod (Pi.basis bc)).map e0.symm
    let diag : ((Σ w, Free.ChooseBasisIndex ℝ (ArchRealFiber E.metric w)) ⊕
        (Σ w, Free.ChooseBasisIndex ℝ (WeightedComplexFiber E.metric w))) → ℝ :=
      Sum.elim (fun p ↦ r p.1.1) (fun p ↦ r p.1.1)
    have hdiag : LinearMap.toMatrix b_tot b_tot D.toLinearMap = Matrix.diagonal diag := by
      ext k l
      have hD_apply : ∀ m, D.toLinearMap (b_tot m) = diag m • b_tot m := by
        rintro (⟨w, i⟩ | ⟨w, j⟩)
        · refine ambientArchSpace.ext (funext fun w' ↦ ?_) (funext fun w' ↦ ?_)
          · change r w'.1 • _ = _
            by_cases hw : w' = w
            · subst hw; simp [b_tot, e0, diag, Pi.basis_apply]
            · simp [b_tot, e0, diag, Pi.basis_apply, hw]
          · simp [b_tot, e0, diag, Pi.basis_apply]; rfl
        · refine ambientArchSpace.ext (funext fun w' ↦ ?_) (funext fun w' ↦ ?_)
          · simp [b_tot, e0, diag, Pi.basis_apply]; rfl
          · change r w'.1 • _ = _
            by_cases hw : w' = w
            · subst hw; simp [b_tot, e0, diag, Pi.basis_apply]
            · simp [b_tot, e0, diag, Pi.basis_apply, hw]
      rw [LinearMap.toMatrix_apply, hD_apply l, map_smul, Finsupp.smul_apply, smul_eq_mul,
        b_tot.repr_self, Matrix.diagonal_apply]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]
    have hD_det : D.toLinearMap.det = ∏ w : InfinitePlace K, r w ^ (w.mult * E.rank) := by
      rw [← LinearMap.det_toMatrix b_tot, hdiag, Matrix.det_diagonal, Fintype.prod_sum_type,
        Fintype.prod_sigma, Fintype.prod_sigma]
      let b0 := Module.finBasis K V
      have hr_rk : ∀ w : {w : InfinitePlace K // w.IsReal},
          Fintype.card (Free.ChooseBasisIndex ℝ (ArchRealFiber E.metric w)) = E.rank := fun w ↦ by
        rw [← Module.finrank_eq_card_basis (br w),
          (ArchRealFiber.linearEquiv E.metric w).finrank_eq,
          ← Module.finrank_mul_finrank ℝ (ScalarLift (w.1.embedding_of_isReal w.2)),
          (ScalarLift.algEquiv (φ := w.1.embedding_of_isReal w.2)).toLinearEquiv.finrank_eq,
          Module.finrank_self ℝ, one_mul,
          Module.finrank_eq_card_basis (b0.baseChange _), Fintype.card_fin, rank_def]
      have hc_rk : ∀ w : {w : InfinitePlace K // w.IsComplex},
          Fintype.card (Free.ChooseBasisIndex ℝ (WeightedComplexFiber E.metric w)) =
            2 * E.rank := fun w ↦ by
        let e : WeightedComplexFiber E.metric w ≃ₗ[ℝ] PlaceFiber w.1.embedding V :=
          { toFun := WeightedComplexFiber.val, invFun := WeightedComplexFiber.of,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        let e_fin : PlaceFiber w.1.embedding V ≃ₗ[ℂ] (Fin (Module.finrank K V) → ℂ) :=
          ((b0.baseChange (ScalarLift w.1.embedding)).equivFun.restrictScalars ℂ).trans
            (LinearEquiv.piCongrRight fun _ ↦
              (ScalarLift.algEquiv (φ := w.1.embedding)).toLinearEquiv)
        rw [← Module.finrank_eq_card_basis (bc w), e.finrank_eq,
          (e_fin.restrictScalars ℝ).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Complex.finrank_real_complex, rank_def]
        ring
      simp_rw [diag, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, hr_rk,
        hc_rk]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
        (fun w ↦ w.IsReal)]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [Finset.prod_subtype (p := fun w : InfinitePlace K ↦ w.IsReal)
          (Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal))
          (fun _ ↦ by simp) (fun w ↦ r w ^ (w.mult * E.rank))]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [InfinitePlace.mult_isReal w, one_mul]
      · rw [Finset.prod_subtype (p := fun w : InfinitePlace K ↦ w.IsComplex)
          (Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal))
          (fun _ ↦ by simp [InfinitePlace.not_isReal_iff_isComplex])
          (fun w ↦ r w ^ (w.mult * E.rank))]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [InfinitePlace.mult_isComplex w]
    rw [hD_det, abs_of_pos (Finset.prod_pos fun w _ ↦ pow_pos (hr w) _)]
  rw [covolume_def, covolume_def, hlat_comap, ambientVolume_def, ambientVolume_def,
    ZLattice.covolume_comap _ volume volume Ψ.measurePreserving,
    ZLattice.covolume_comap_continuousLinearEquiv E.realLattice D.symm volume,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.det_coe_symm, abs_inv, inv_inv, hdet_D]

/-- Scaling law for `chiHat` under placewise archimedean rescaling. -/
theorem chiHat_scaleMetric (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) :
    (E.scaleMetric r hr).chiHat =
      E.chiHat - (E.rank : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (r w) := by
  rw [chiHat_def, chiHat_def, covolume_scaleMetric E r hr]
  have hprod_pos : 0 < ∏ w : InfinitePlace K, r w ^ (w.mult * E.rank) :=
    Finset.prod_pos fun w _ ↦ pow_pos (hr w) _
  rw [Real.log_mul hprod_pos.ne' E.covolume_pos.ne',
    Real.log_prod (fun w _ ↦ (pow_pos (hr w) _).ne')]
  simp_rw [Real.log_pow, Nat.cast_mul]
  rw [show (∑ x : InfinitePlace K, (x.mult : ℝ) * (E.rank : ℝ) * Real.log (r x)) =
      (E.rank : ℝ) * ∑ x : InfinitePlace K, (x.mult : ℝ) * Real.log (r x) by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Scaling law for `arakelovDeg` under placewise archimedean rescaling. -/
theorem arakelovDeg_scaleMetric (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) :
    (E.scaleMetric r hr).arakelovDeg =
      E.arakelovDeg - (E.rank : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (r w) := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_scaleMetric, rank_def, rank_def]
  ring

end MetricScaling

section OrthogonalSum

variable {K V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]

omit [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
  [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂] in
private lemma placeFiberProd_inl {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    (x : PlaceFiber φ V₁) :
    placeFiberProd φ (placeFiberMap φ (LinearMap.inl K V₁ V₂) x) = (x, 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v₁ =>
    rw [placeFiberMap_tmul, LinearMap.inl_apply, placeFiberProd_tmul, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.mk_add_mk, add_zero]

omit [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
  [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂] in
private lemma placeFiberProd_inr {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    (y : PlaceFiber φ V₂) :
    placeFiberProd φ (placeFiberMap φ (LinearMap.inr K V₁ V₂) y) = (0, y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a v₂ =>
    rw [placeFiberMap_tmul, LinearMap.inr_apply, placeFiberProd_tmul, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.mk_add_mk, add_zero]

/-- Covolume multiplicativity on orthogonal direct sums:
$\mathrm{covol}(\overline{E}_1 \oplus \overline{E}_2) = \mathrm{covol}(\overline{E}_1) \cdot
\mathrm{covol}(\overline{E}_2)$. -/
theorem covolume_orthSum (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.orthSum E₂).covolume = E₁.covolume * E₂.covolume := by
  classical
  have _ : FiniteDimensional K V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : FiniteDimensional K V₂ := Module.Finite.of_isFullLattice E₂.lattice
  let E := E₁.orthSum E₂
  let U : Submodule K (V₁ × V₂) := LinearMap.range (LinearMap.inl K V₁ V₂)
  have hcov := covolume_exact E U
  let e₁ : V₁ ≃ₗ[K] U :=
    { toFun := fun v₁ ↦ ⟨(v₁, 0), v₁, rfl⟩
      invFun := fun u ↦ u.1.1
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨_, ⟨v₁, rfl⟩⟩; rfl }
  have hsub_eq : (LinearMap.inl K V₁ V₂).comp e₁.symm.toLinearMap = U.subtype := by
    ext1 ⟨⟨a, b⟩, v₁, hv₁⟩
    have hb : (0 : V₂) = b := congrArg Prod.snd hv₁
    exact Prod.ext rfl hb
  have hsub : (E.subspace U).comapEquiv e₁ = E₁ := by
    ext1
    · ext v₁
      rw [comapEquiv_lattice, Submodule.mem_comap, mem_subspace_lattice]
      simp [E, orthSum_lattice, e₁]
    · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
      · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner, subspace_metric,
          HermitianMetric.subspace_realCore_inner,
          show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
          HermitianMetric.orthSum_realCore_inner]
        have hmap_inl : ∀ z : PlaceFiber (w.1.embedding_of_isReal w.2) V₁,
            placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype (placeFiberEquiv _ e₁ z) =
              placeFiberMap (w.1.embedding_of_isReal w.2) (LinearMap.inl K V₁ V₂) z := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a v₁ => rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul]; rfl
          | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
        rw [hmap_inl x, hmap_inl y, placeFiberProd_inl, placeFiberProd_inl,
          core_inner_zero_left (E₂.metric.realCore w), add_zero]
      · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner, subspace_metric,
          HermitianMetric.subspace_complexCore_inner,
          show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
          HermitianMetric.orthSum_complexCore_inner]
        have hmap_inl : ∀ z : PlaceFiber w.1.embedding V₁,
            placeFiberMap w.1.embedding U.subtype (placeFiberEquiv _ e₁ z) =
              placeFiberMap w.1.embedding (LinearMap.inl K V₁ V₂) z := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a v₁ => rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul]; rfl
          | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
        rw [hmap_inl x, hmap_inl y, placeFiberProd_inl, placeFiberProd_inl,
          core_inner_zero_left (E₂.metric.complexCore w), add_zero]
  let e₂ : V₂ ≃ₗ[K] ((V₁ × V₂) ⧸ U) :=
    { toFun := fun v₂ ↦ U.mkQ (0, v₂)
      invFun := U.liftQ (LinearMap.snd K V₁ V₂) (by
        rintro p ⟨v₁, rfl⟩; simp)
      map_add' := fun a b ↦ by
        change U.mkQ (0, a + b) = U.mkQ (0, a) + U.mkQ (0, b)
        rw [← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun r a ↦ by
        change U.mkQ (0, r • a) = r • U.mkQ (0, a)
        rw [← map_smul, Prod.smul_mk, smul_zero]
      left_inv := fun v₂ ↦ by simp
      right_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H p =>
          change U.mkQ (0, U.liftQ (LinearMap.snd K V₁ V₂) _ (Submodule.Quotient.mk p)) =
            Submodule.Quotient.mk p
          rw [Submodule.liftQ_apply, LinearMap.snd_apply, Submodule.mkQ_apply,
            Submodule.Quotient.eq]
          exact ⟨-p.1, by ext <;> simp⟩ }
  have hquot : (E.quotient U).comapEquiv e₂ = E₂ := by
    ext1
    · ext v₂
      rw [comapEquiv_lattice, Submodule.mem_comap, mem_quotient_lattice]
      simp only [LinearMap.coe_restrictScalars, e₂, E, orthSum_lattice, Submodule.mem_prod]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨_, hb⟩, hab⟩
        change U.mkQ (a, b) = U.mkQ (0, v₂) at hab
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hab
        obtain ⟨v₁, hv₁⟩ := hab
        have h2 : (0 : V₂) = b - v₂ := congrArg Prod.snd hv₁
        rwa [sub_eq_zero.mp h2.symm] at hb
      · intro hv₂; exact ⟨(0, v₂), ⟨E₁.lattice.zero_mem, hv₂⟩, rfl⟩
    · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
      · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner, quotient_metric,
          HermitianMetric.quotient_realCore_inner]
        let Sr := HermitianMetric.quotientRealSub E.metric U w
        have _ : CompleteSpace Sr := FiniteDimensional.completeSpace ℝ _
        let zx : ArchRealFiber E.metric w :=
          ArchRealFiber.of (placeFiberMap _ (LinearMap.inr K V₁ V₂) x)
        let zy : ArchRealFiber E.metric w :=
          ArchRealFiber.of (placeFiberMap _ (LinearMap.inr K V₁ V₂) y)
        have hq_fn : ∀ z : PlaceFiber (w.1.embedding_of_isReal w.2) V₂,
            HermitianMetric.quotientRealEquiv E.metric U w (placeFiberEquiv _ e₂ z) =
              Submodule.Quotient.mk (p := Sr)
                (ArchRealFiber.of (placeFiberMap _ (LinearMap.inr K V₁ V₂) z)) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul a v₂ =>
            rw [placeFiberEquiv_tmul, show e₂ v₂ = U.mkQ (0, v₂) from rfl,
              HermitianMetric.quotientRealEquiv_tmul_mk, placeFiberMap_tmul, LinearMap.inr_apply]
          | add u v hu hv =>
            rw [map_add, map_add, map_add, hu, hv]
            rfl
        have hzx_orth : zx ∈ Srᗮ := by
          rw [Submodule.mem_orthogonal]
          intro s hs
          dsimp only [Sr] at hs
          rw [quotientRealSub_eq, Submodule.mem_map] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          obtain ⟨u0, hu0⟩ := LinearMap.mem_range.mp ht
          have hu_inl : placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype u0 =
              placeFiberMap (w.1.embedding_of_isReal w.2) (LinearMap.inl K V₁ V₂)
                (placeFiberMap _ e₁.symm.toLinearMap u0) := by
            rw [← LinearMap.comp_apply, ← placeFiberMap_comp, hsub_eq]
          rw [ArchRealFiber.inner_of_eq, LinearEquiv.coe_toLinearMap,
            ArchRealFiber.linearEquiv_symm_apply,
            show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
            HermitianMetric.orthSum_realCore_inner, ← hu0, hu_inl, placeFiberProd_inl,
            placeFiberProd_inr, core_inner_zero_right (E₁.metric.realCore w),
            core_inner_zero_left (E₂.metric.realCore w), add_zero]
        have hzy_orth : zy ∈ Srᗮ := by
          rw [Submodule.mem_orthogonal]
          intro s hs
          dsimp only [Sr] at hs
          rw [quotientRealSub_eq, Submodule.mem_map] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          obtain ⟨u0, hu0⟩ := LinearMap.mem_range.mp ht
          have hu_inl : placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype u0 =
              placeFiberMap (w.1.embedding_of_isReal w.2) (LinearMap.inl K V₁ V₂)
                (placeFiberMap _ e₁.symm.toLinearMap u0) := by
            rw [← LinearMap.comp_apply, ← placeFiberMap_comp, hsub_eq]
          rw [ArchRealFiber.inner_of_eq, LinearEquiv.coe_toLinearMap,
            ArchRealFiber.linearEquiv_symm_apply,
            show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
            HermitianMetric.orthSum_realCore_inner, ← hu0, hu_inl, placeFiberProd_inl,
            placeFiberProd_inr, core_inner_zero_right (E₁.metric.realCore w),
            core_inner_zero_left (E₂.metric.realCore w), add_zero]
        rw [hq_fn x, hq_fn y]
        change inner ℝ (Sr.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sr) zx))
            (Sr.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sr) zy)) = _
        rw [Submodule.quotientEquivOrthogonal_mk _ _ hzx_orth,
          Submodule.quotientEquivOrthogonal_mk _ _ hzy_orth, Submodule.coe_inner,
          ArchRealFiber.inner_of_eq,
          show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
          HermitianMetric.orthSum_realCore_inner, placeFiberProd_inr, placeFiberProd_inr,
          core_inner_zero_left (E₁.metric.realCore w), zero_add]
      · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner, quotient_metric,
          HermitianMetric.quotient_complexCore_inner]
        let Sc := HermitianMetric.quotientComplexSub E.metric U w
        have _ : CompleteSpace Sc := FiniteDimensional.completeSpace ℂ _
        let zx : ArchComplexFiber E.metric w :=
          ArchComplexFiber.of (placeFiberMap _ (LinearMap.inr K V₁ V₂) x)
        let zy : ArchComplexFiber E.metric w :=
          ArchComplexFiber.of (placeFiberMap _ (LinearMap.inr K V₁ V₂) y)
        have hq_fn : ∀ z : PlaceFiber w.1.embedding V₂,
            HermitianMetric.quotientComplexEquiv E.metric U w (placeFiberEquiv _ e₂ z) =
              Submodule.Quotient.mk (p := Sc)
                (ArchComplexFiber.of (placeFiberMap _ (LinearMap.inr K V₁ V₂) z)) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul a v₂ =>
            rw [placeFiberEquiv_tmul, show e₂ v₂ = U.mkQ (0, v₂) from rfl,
              HermitianMetric.quotientComplexEquiv_tmul_mk, placeFiberMap_tmul, LinearMap.inr_apply]
          | add u v hu hv =>
            rw [map_add, map_add, map_add, hu, hv]
            rfl
        have hzx_orth : zx ∈ Scᗮ := by
          rw [Submodule.mem_orthogonal]
          intro s hs
          dsimp only [Sc] at hs
          rw [quotientComplexSub_eq, Submodule.mem_map] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          obtain ⟨u0, hu0⟩ := LinearMap.mem_range.mp ht
          have hu_inl : placeFiberMap w.1.embedding U.subtype u0 =
              placeFiberMap w.1.embedding (LinearMap.inl K V₁ V₂)
                (placeFiberMap _ e₁.symm.toLinearMap u0) := by
            rw [← LinearMap.comp_apply, ← placeFiberMap_comp, hsub_eq]
          rw [ArchComplexFiber.inner_of_eq, LinearEquiv.coe_toLinearMap,
            ArchComplexFiber.linearEquiv_symm_apply,
            show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
            HermitianMetric.orthSum_complexCore_inner, ← hu0, hu_inl, placeFiberProd_inl,
            placeFiberProd_inr, core_inner_zero_right (E₁.metric.complexCore w),
            core_inner_zero_left (E₂.metric.complexCore w), add_zero]
        have hzy_orth : zy ∈ Scᗮ := by
          rw [Submodule.mem_orthogonal]
          intro s hs
          dsimp only [Sc] at hs
          rw [quotientComplexSub_eq, Submodule.mem_map] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          obtain ⟨u0, hu0⟩ := LinearMap.mem_range.mp ht
          have hu_inl : placeFiberMap w.1.embedding U.subtype u0 =
              placeFiberMap w.1.embedding (LinearMap.inl K V₁ V₂)
                (placeFiberMap _ e₁.symm.toLinearMap u0) := by
            rw [← LinearMap.comp_apply, ← placeFiberMap_comp, hsub_eq]
          rw [ArchComplexFiber.inner_of_eq, LinearEquiv.coe_toLinearMap,
            ArchComplexFiber.linearEquiv_symm_apply,
            show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
            HermitianMetric.orthSum_complexCore_inner, ← hu0, hu_inl, placeFiberProd_inl,
            placeFiberProd_inr, core_inner_zero_right (E₁.metric.complexCore w),
            core_inner_zero_left (E₂.metric.complexCore w), add_zero]
        rw [hq_fn x, hq_fn y]
        change inner ℂ (Sc.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sc) zx))
            (Sc.quotientEquivOrthogonal (Submodule.Quotient.mk (p := Sc) zy)) = _
        rw [Submodule.quotientEquivOrthogonal_mk _ _ hzx_orth,
          Submodule.quotientEquivOrthogonal_mk _ _ hzy_orth, Submodule.coe_inner,
          ArchComplexFiber.inner_of_eq,
          show E.metric = E₁.metric.orthSum E₂.metric from orthSum_metric E₁ E₂,
          HermitianMetric.orthSum_complexCore_inner, placeFiberProd_inr, placeFiberProd_inr,
          core_inner_zero_left (E₁.metric.complexCore w), zero_add]
  have hc1 := congrArg HermitianLattice.covolume hsub
  have hc2 := congrArg HermitianLattice.covolume hquot
  rw [covolume_comapEquiv] at hc1 hc2
  rw [hcov, hc1, hc2]

/-- Additivity of `chiHat` under orthogonal direct sums. -/
theorem chiHat_orthSum (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.orthSum E₂).chiHat = E₁.chiHat + E₂.chiHat := by
  rw [chiHat_def, chiHat_def, chiHat_def, covolume_orthSum,
    Real.log_mul E₁.covolume_pos.ne' E₂.covolume_pos.ne']
  ring

/-- Additivity of `arakelovDeg` under orthogonal direct sums. -/
theorem arakelovDeg_orthSum (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.orthSum E₂).arakelovDeg = E₁.arakelovDeg + E₂.arakelovDeg := by
  have _ : FiniteDimensional K V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : FiniteDimensional K V₂ := Module.Finite.of_isFullLattice E₂.lattice
  rw [arakelovDeg_def, arakelovDeg_def, arakelovDeg_def, chiHat_orthSum,
    rank_def, rank_def, rank_def, Module.finrank_prod, Nat.cast_add]
  ring

end OrthogonalSum

/-- Non-degeneracy witness for exact-sequence additivity, metric rescaling, and orthogonal
direct sums over `ℚ²`. -/
private theorem exists_nondegenerate_exact_covolume_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)) (U : Submodule ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧
      E.covolume = (E.subspace U).covolume * (E.quotient U).covolume ∧
      E.arakelovDeg = (E.subspace U).arakelovDeg + (E.quotient U).arakelovDeg ∧
      (E.scaleMetric (fun _ ↦ 2) (fun _ ↦ zero_lt_two)).covolume = 4 * E.covolume := by
  classical
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  let U : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  have hE_rk : E.rank = 2 := by rw [rank_def, Module.finrank_fin_fun]
  have hscale := covolume_scaleMetric E (fun _ ↦ (2 : ℝ)) (fun _ ↦ zero_lt_two)
  have hprod : (∏ w : InfinitePlace ℚ, (2 : ℝ) ^ (w.mult * E.rank)) = 4 := by
    have _ : Fintype {w : InfinitePlace ℚ // w.IsReal} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    have _ : Fintype {w : InfinitePlace ℚ // w.IsComplex} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := ℚ)
    rw [Module.finrank_self] at hsum
    have hcp : InfinitePlace.nrComplexPlaces ℚ = 0 := by omega
    have hrp : InfinitePlace.nrRealPlaces ℚ = 1 := by omega
    have hc0 : Fintype.card {w : InfinitePlace ℚ // w.IsComplex} = 0 := by convert hcp
    have hr1 : Fintype.card {w : InfinitePlace ℚ // w.IsReal} = 1 := by convert hrp
    have hc0' : Fintype.card {w : InfinitePlace ℚ // ¬ w.IsReal} = 0 := by
      convert hc0 using 1
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
        InfinitePlace.not_isReal_iff_isComplex)
    have hcard : Fintype.card (InfinitePlace ℚ) = 1 := by
      have hpart := Fintype.card_subtype_compl (fun w : InfinitePlace ℚ ↦ w.IsReal)
      have hle : Fintype.card {w : InfinitePlace ℚ // w.IsReal} ≤ Fintype.card (InfinitePlace ℚ) :=
        Fintype.card_subtype_le _
      omega
    obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hcard
    rw [Finset.prod_eq_single w₀ (fun w _ hne ↦ absurd (hw₀ w) hne)
      (fun h ↦ absurd (Finset.mem_univ w₀) h), hE_rk]
    have hreal : w₀.IsReal := by
      by_contra hnr
      have hc := InfinitePlace.not_isReal_iff_isComplex.mp hnr
      have hpos : 0 < Fintype.card {w : InfinitePlace ℚ // w.IsComplex} :=
        Fintype.card_pos_iff.mpr ⟨⟨w₀, hc⟩⟩
      omega
    rw [InfinitePlace.mult_isReal ⟨w₀, hreal⟩, one_mul]
    norm_num
  rw [hprod] at hscale
  exact ⟨E, U, hE_rk, covolume_exact E U, arakelovDeg_add E U, hscale⟩

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
