/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceSubphase
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompletionDerivation

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurvePhase
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

/-!
# Alternating Embedded Blowup Chains and Multiplicity Descent in Dimension Three

This module develops scheme-level embedded blowup chains for eliminating the maximal multiplicity
locus `equimultipleLocus H m` (`m ≥ 2`) on a 3-dimensional embedded hypersurface proper over
`Spec S` (`S` complete Noetherian local) once all equimultiple curves are regular:

1. **Tower Transitivity** (`PaperLib.AlgebraicGeometry.IsEmbeddedBlowupTower.trans`):
   transitivity of finite embedded blowup towers.
2. **Stalk-Level Blowup Step Predicates** (`PaperLib.AlgebraicGeometry.IsPointBlowupStep`,
   `PaperLib.AlgebraicGeometry.IsDim3CurveBlowupStep`, `.comp_equiv_right`): stalk-level local
   ring homomorphism characterizations of closed-point blowup steps and 3-dimensional regular curve
   blowup steps along height-2 primes, closed under right-composition with stalk isomorphisms.
3. **Zero-Dimensional Equimultiple Locus**
   (`PaperLib.AlgebraicGeometry.isClosed_singleton_of_equimultipleCurves_empty`): on a 3-fold
   embedded hypersurface with no equimultiple curves of multiplicity `m ≥ 2`, every point of
   `equimultipleLocus H m` is closed.
4. **Multiplicity Descent from Chain Termination**
   (`PaperLib.AlgebraicGeometry.exists_embeddedBlowupTower_empty_equimultipleLocus_of_no_chain`):
   reduces the existence of a multiplicity-lowering embedded blowup tower (`∀ w, multAt H₁ w < m`)
   to ruling out infinite active 3-dimensional equimultiple blowup chains with infinitely many
   closed-point blowups and exceptional-divisor containment at every curve blowup step.

## References

- S. D. Cutkosky, *Resolution of Singularities*, Grad. Stud. Math., vol. 63, Amer. Math. Soc.,
  2004, DOI `10.1090/gsm/063`.
- S. S. Abhyankar, *Resolution of Singularities of Embedded Algebraic Surfaces*, Springer,
  1998, DOI `10.1007/978-3-662-03580-1`.
- V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive
  characteristic. I, II*, J. Algebra **320** (2008), 1051–1082, DOI
  `10.1016/j.jalgebra.2008.03.032`, and **321** (2009), 1836–1976, DOI
  `10.1016/j.jalgebra.2008.11.030`.
- V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*,
  J. Algebra **529** (2019), 268–535, DOI `10.1016/j.jalgebra.2019.02.017`.
-/

public section

universe u

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section TowerTrans

/-- Transitivity of `IsEmbeddedBlowupTower`. -/
theorem IsEmbeddedBlowupTower.trans
    {W₂ X₂ W₁ X₁ W₀ X₀ : Scheme.{u}} {ι₂ : X₂ ⟶ W₂} {ι₁ : X₁ ⟶ W₁} {ι₀ : X₀ ⟶ W₀}
    {H₂ : EmbeddedHypersurface W₂ X₂ ι₂} {H₁ : EmbeddedHypersurface W₁ X₁ ι₁}
    {H₀ : EmbeddedHypersurface W₀ X₀ ι₀}
    (h₂₁ : IsEmbeddedBlowupTower H₂ H₁) (h₁₀ : IsEmbeddedBlowupTower H₁ H₀) :
    IsEmbeddedBlowupTower H₂ H₀ := by
  induction h₁₀ with
  | refl => exact h₂₁
  | step I hI _ ih => exact .step I hI ih

end TowerTrans

/-! ### Section 1: Abstract Active Blowup Step Predicates -/

section StepPredicates

/-- Predicate recording that `φ : A →+* A'` realizes a closed-point blowup step on a local ring
`A`, sending `f` of multiplicity `m` to `φ f = u * φ a ^ m * f'` with exceptional divisor generator
`e' = φ a`. -/
@[expose] def IsPointBlowupStep {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A]
    (m : ℕ) (φ : A →+* A') (f : A) (f' e' : A') : Prop :=
  ∃ (a : A), a ∈ maximalIdeal A ∧ a ∉ maximalIdeal A ^ 2 ∧
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
      P.comap (algebraMap A B) = maximalIdeal A ∧
      algebraMap A B a ∈ P ∧
      ∃ (e : Localization.AtPrime P ≃+* A') (u : A'),
        IsUnit u ∧
        φ = e.toRingHom.comp
          ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B)) ∧
        φ f = u * φ a ^ m * f' ∧
        e' = φ a

/-- Predicate recording that `φ : A →+* A'` realizes a 3D regular permissible curve blowup step
centered at a height-2 prime `p`, sending `f ∈ p^m` to `φ f = u * φ a ^ m * f'` with exceptional
divisor generator `e' = φ a`. -/
@[expose] def IsDim3CurveBlowupStep {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A]
    (m : ℕ) (φ : A →+* A') (p : Ideal A) (f : A) (f' e' : A') : Prop :=
  p.IsPrime ∧
  ringKrullDim (A ⧸ p) = 1 ∧
  (∃ u v z : A, Ideal.span ({u, v, z} : Set A) = maximalIdeal A ∧
    p = Ideal.span ({u, z} : Set A)) ∧
  f ∈ p ^ m ∧
  ∃ (a : A), a ∈ p ∧ a ∉ maximalIdeal A ^ 2 ∧
    let B := p.affineBlowup a (Localization.Away a)
    ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
      P.comap (algebraMap A B) = maximalIdeal A ∧
      algebraMap A B a ∈ P ∧
      ∃ (e : Localization.AtPrime P ≃+* A') (u : A'),
        IsUnit u ∧
        φ = e.toRingHom.comp
          ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B)) ∧
        φ f = u * φ a ^ m * f' ∧
        e' = φ a

/-- Right-composition of `IsPointBlowupStep` with a ring isomorphism transporting `f'`. -/
theorem IsPointBlowupStep.comp_equiv_right {A A' A'' : Type u}
    [CommRing A] [CommRing A'] [CommRing A''] [IsLocalRing A]
    {m : ℕ} {φ : A →+* A'} {f : A} {f' e' : A'}
    (h : IsPointBlowupStep m φ f f' e') (eIso : A' ≃+* A'')
    {v f'' : A''} (hv : IsUnit v) (hf' : eIso f' = v * f'') :
    IsPointBlowupStep m (eIso.toRingHom.comp φ) f f'' (eIso e') := by
  obtain ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, hφ, hφf, he'⟩ := h
  refine ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e.trans eIso, eIso u * v,
    (hu.map eIso.toRingHom).mul hv, ?_, ?_, ?_⟩
  · rw [hφ]; ext x; rfl
  · change eIso (φ f) = eIso u * v * (eIso (φ a)) ^ m * f''
    rw [hφf, map_mul, map_mul, map_pow, hf']
    ring
  · exact congrArg eIso he'

/-- Right-composition of `IsDim3CurveBlowupStep` with a ring isomorphism transporting `f'`. -/
theorem IsDim3CurveBlowupStep.comp_equiv_right {A A' A'' : Type u}
    [CommRing A] [CommRing A'] [CommRing A''] [IsLocalRing A]
    {m : ℕ} {φ : A →+* A'} {p : Ideal A} {f : A} {f' e' : A'}
    (h : IsDim3CurveBlowupStep m φ p f f' e') (eIso : A' ≃+* A'')
    {v f'' : A''} (hv : IsUnit v) (hf' : eIso f' = v * f'') :
    IsDim3CurveBlowupStep m (eIso.toRingHom.comp φ) p f f'' (eIso e') := by
  obtain ⟨hp_prime, hp_dim, hp_reg, hf_p,
    a, ha_p, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, hφ, hφf, he'⟩ := h
  refine ⟨hp_prime, hp_dim, hp_reg, hf_p,
    a, ha_p, ha_2, P, hP_prime, hP_max, hP_over, haP, e.trans eIso, eIso u * v,
    (hu.map eIso.toRingHom).mul hv, ?_, ?_, ?_⟩
  · rw [hφ]; ext x; rfl
  · change eIso (φ f) = eIso u * v * (eIso (φ a)) ^ m * f''
    rw [hφf, map_mul, map_mul, map_pow, hf']
    ring
  · exact congrArg eIso he'

/-- Stalk homomorphism `W.presheaf.stalk w →+* W'.presheaf.stalk w'` along `f : W' ⟶ W`
given an equality `hw : f w' = w`. -/
private noncomputable def stalkHomOfEq {W W' : Scheme.{u}} (f : W' ⟶ W) {w : W} {w' : W'}
    (hw : f w' = w) : W.presheaf.stalk w →+* W'.presheaf.stalk w' :=
  (f.stalkMap w').hom.comp
    (W.presheaf.stalkCongr (Inseparable.of_eq hw.symm)).hom.hom

private theorem isLocalHom_stalkHomOfEq {W W' : Scheme.{u}} (f : W' ⟶ W) {w : W} {w' : W'}
    (hw : f w' = w) : IsLocalHom (stalkHomOfEq f hw) := by
  subst hw
  have h1 : stalkHomOfEq f rfl = (f.stalkMap w').hom := by
    ext x; simp [stalkHomOfEq]
  rw [h1]
  infer_instance

/-- Wrapper around `stalkIso_of_notMem_support` for an explicit base point `w` with
`I.blowupToBase w' = w`. -/
private theorem stalkIso_of_notMem_support_of_eq {W X : Scheme.{u}} [IsNoetherian W]
    (ι : X ⟶ W) [IsClosedImmersion ι] (I : W.IdealSheafData)
    {w : W} {w' : I.blowup} (hw_eq : I.blowupToBase w' = w)
    (hw_not : w ∉ (I.support : Set W)) :
    ∃ e : W.presheaf.stalk w ≃+* I.blowup.presheaf.stalk w',
      e.toRingHom = stalkHomOfEq I.blowupToBase hw_eq ∧
      (ι.ker.stalkIdeal w).map e.toRingHom = (I.blowupMap ι).ker.stalkIdeal w' ∧
      ∀ J : W.IdealSheafData,
        (J.stalkIdeal w).map e.toRingHom = (J.comap I.blowupToBase).stalkIdeal w' := by
  subst hw_eq
  obtain ⟨e, he_hom, he_ker, he_J⟩ := stalkIso_of_notMem_support ι I hw_not
  refine ⟨e, ?_, he_ker, he_J⟩
  rw [he_hom]
  ext x
  simp [stalkHomOfEq]

/-- Wrapper around `exists_pointStep_chart_data` for an explicit base point `w` with
`I.blowupToBase w' = w`. -/
private theorem exists_pointStep_chart_data_of_eq {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {w : W} {w' : I.blowup} (hw_eq : I.blowupToBase w' = w)
    (hw'_cl : IsClosed ({w'} : Set I.blowup))
    (hI_w : I.stalkIdeal w = maximalIdeal (W.presheaf.stalk w))
    (hdim_w : ringKrullDim (W.presheaf.stalk w) = 3)
    {m : ℕ} (hm : multAt H w = m)
    {f : W.presheaf.stalk w} (hf : ι.ker.stalkIdeal w = Ideal.span {f})
    {f' : I.blowup.presheaf.stalk w'} (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'}) :
    ∃ e' : I.blowup.presheaf.stalk w',
      IsPointBlowupStep m (stalkHomOfEq I.blowupToBase hw_eq) f f' e' ∧
      (I.comap I.blowupToBase).stalkIdeal w' = Ideal.span {e'} := by
  subst hw_eq
  obtain ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, hφ, hφf, hexc⟩ :=
    exists_pointStep_chart_data H I hI hw'_cl hI_w hdim_w hm hf hf'
  have hst_eq : stalkHomOfEq I.blowupToBase rfl = (I.blowupToBase.stalkMap w').hom := by
    ext x; simp [stalkHomOfEq]
  refine ⟨(I.blowupToBase.stalkMap w').hom a, ?_, ?_⟩
  · refine ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, ?_, ?_, ?_⟩
    · rw [hst_eq, ← hφ]
    · rw [hst_eq, ← hφ]; exact hφf
    · rw [hst_eq]
  · rw [← hφ]; exact hexc

/-- Wrapper around `exists_curveStep_chart_data` for an explicit base point `w` with
`I.blowupToBase w' = w`. -/
private theorem exists_curveStep_chart_data_of_eq {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {w : W} {w' : I.blowup} (hw_eq : I.blowupToBase w' = w)
    (hw'_cl : IsClosed ({w'} : Set I.blowup))
    {p : Ideal (W.presheaf.stalk w)} [p.IsPrime]
    (hI_w : I.stalkIdeal w = p)
    (hdim_w : ringKrullDim (W.presheaf.stalk w) = 3)
    (hdim_p : ringKrullDim (W.presheaf.stalk w ⧸ p) = 1)
    (hp_reg : ∃ u v z : W.presheaf.stalk w,
      Ideal.span ({u, v, z} : Set (W.presheaf.stalk w)) = maximalIdeal (W.presheaf.stalk w) ∧
      p = Ideal.span ({u, z} : Set (W.presheaf.stalk w)))
    {m : ℕ} (hm : multAt H w = m)
    {f : W.presheaf.stalk w} (hf : ι.ker.stalkIdeal w = Ideal.span {f})
    (hf_p : f ∈ p ^ m)
    {f' : I.blowup.presheaf.stalk w'}
    (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'}) :
    ∃ e' : I.blowup.presheaf.stalk w',
      IsDim3CurveBlowupStep m (stalkHomOfEq I.blowupToBase hw_eq) p f f' e' ∧
      (I.comap I.blowupToBase).stalkIdeal w' = Ideal.span {e'} := by
  subst hw_eq
  obtain ⟨a, ha_p, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, hφ, hφf, hexc⟩ :=
    exists_curveStep_chart_data H I hI hw'_cl hI_w hdim_w hdim_p hm hf hf_p hf'
  have hst_eq : stalkHomOfEq I.blowupToBase rfl = (I.blowupToBase.stalkMap w').hom := by
    ext x; simp [stalkHomOfEq]
  refine ⟨(I.blowupToBase.stalkMap w').hom a, ?_, ?_⟩
  · refine ⟨inferInstance, hdim_p, hp_reg, hf_p,
      a, ha_p, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, ?_, ?_, ?_⟩
    · rw [hst_eq, ← hφ]
    · rw [hst_eq, ← hφ]; exact hφf
    · rw [hst_eq]
  · rw [← hφ]; exact hexc

/-- Helper: if `e : R ≃+* S` transports `Ideal.span {f}` to `Ideal.span {g}` with `g ≠ 0` in a
domain `S`, then `e f = u * g` for a unit `u : S`. -/
private theorem exists_isUnit_mul_of_map_span_eq' {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain S] (e : R ≃+* S) {f : R} {g : S} (hg0 : g ≠ 0)
    (hmap : (Ideal.span {f}).map e.toRingHom = Ideal.span {g}) :
    ∃ u : S, IsUnit u ∧ e f = u * g := by
  have hspan : Ideal.span {e f} = Ideal.span {g} := by
    rw [← hmap, Ideal.map_span, Set.image_singleton]; rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span rfl)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.subset_span rfl)
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (u * v) = (g * u) * v := by ring
      _ = e f * v := by rw [hu]
      _ = g := hv.symm
      _ = g * 1 := (mul_one _).symm
  exact ⟨u, isUnit_iff_exists_inv.mpr ⟨v, huv⟩, by rw [hu, mul_comm]⟩

/-- Generalization of `exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support` to any ideal sheaf `E`
whose support contains `η` whenever `w ∈ closure {η}`. -/
private theorem stalkIdeal_le_curveIdeal_of_mem_support {W : Scheme.{u}}
    (E : W.IdealSheafData) {η w : W} (hη : η ∈ (E.support : Set W))
    (hw : w ∈ closure ({η} : Set W)) :
    E.stalkIdeal w ≤ (curveIdeal η).stalkIdeal w := by
  have hsp : η ⤳ w := specializes_iff_mem_closure.mpr hw
  rw [stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp]
  have hE_ne_top : E.stalkIdeal η ≠ ⊤ := (mem_support_iff_stalkIdeal_ne_top E η).mp hη
  have hE_le : E.stalkIdeal η ≤ maximalIdeal (W.presheaf.stalk η) :=
    IsLocalRing.le_maximalIdeal hE_ne_top
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  have hηU : η ∈ U := hsp.mem_open U.2 hwU
  rw [E.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU, Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have hg : (W.presheaf.stalkSpecializes hsp).hom.comp (W.presheaf.germ U w hwU).hom =
      (W.presheaf.germ U η hηU).hom :=
    congrArg CommRingCat.Hom.hom (W.presheaf.germ_stalkSpecializes hwU hsp)
  rw [hg, ← Ideal.map_le_iff_le_comap, ← E.stalkIdeal_eq_map_germ ⟨U, hU⟩ η hηU]
  exact hE_le

end StepPredicates

/-! ### Section 2: Zero-Dimensional State and Point Blowup Step -/

section ZeroDimPointBlowup

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [IsAdicComplete (maximalIdeal S) S]

/-- On an embedded hypersurface `H : EmbeddedHypersurface W X ι` with `equimultipleCurves H m = ∅`
(`2 ≤ m`), every point of `equimultipleLocus H m` is closed in `W`. -/
theorem isClosed_singleton_of_equimultipleCurves_empty {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 2 ≤ m)
    (hemp : equimultipleCurves H m = ∅) :
    ∀ w ∈ equimultipleLocus H m, IsClosed ({w} : Set W) := by
  intro w hw
  have hco_ge : (2 : ℕ∞) ≤ Order.coheight w := coheight_ge_two_of_mem_equimultipleLocus H hm hw
  have hco_le : Order.coheight w ≤ 3 :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim w).trans H.dimW)
  have hco_ne2 : Order.coheight w ≠ 2 := fun h2 ↦ by
    have hmem : w ∈ equimultipleCurves H m := ⟨hw, h2⟩
    rw [hemp] at hmem
    exact hmem
  have hco_eq3 : Order.coheight w = 3 := by
    have hne_top : Order.coheight w ≠ ⊤ := ne_top_of_le_ne_top (by decide) hco_le
    lift Order.coheight w to ℕ using hne_top with d hd
    have h2 : 2 ≤ d := by exact_mod_cast hco_ge
    have h3 : d ≤ 3 := by exact_mod_cast hco_le
    have hne : d ≠ 2 := fun h ↦ hco_ne2 (by exact_mod_cast h)
    have : d = 3 := by omega
    exact_mod_cast this
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_contra hne
  have hsp : w ⤳ y := specializes_iff_mem_closure.mpr hy
  have hlt : Order.coheight w < Order.coheight y :=
    coheight_lt_of_specializes_ne_dim3 H.dimW hsp (Ne.symm hne)
  have hy_le : Order.coheight y ≤ 3 :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans H.dimW)
  rw [hco_eq3] at hlt
  exact not_lt_of_ge hy_le hlt

/-- A `SubphaseState S m` whose `equimultipleLocus` is 0-dimensional (every point closed). -/
private structure ZeroDimState (T : Type u) [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    [IsAdicComplete (maximalIdeal T) T] (m : ℕ) where
  /-- Underlying regular-curve state. -/
  toSubphase : SubphaseState T m
  hzero : ∀ w ∈ equimultipleLocus toSubphase.H m, IsClosed ({w} : Set toSubphase.W)

/-- The vanishing ideal sheaf of the 0-dimensional closed set `equimultipleLocus`. -/
private noncomputable abbrev zeroDimIdeal {m : ℕ} (zst : ZeroDimState S m) :
    zst.toSubphase.W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨equimultipleLocus zst.toSubphase.H m, zst.toSubphase.isClosed⟩

private theorem ZeroDimState.isRegular_zeroDimIdeal {m : ℕ} (zst : ZeroDimState S m) :
    IsRegular (zeroDimIdeal zst).subscheme := by
  have _ := zst.toSubphase.H.isNoetherianW
  exact isRegular_subscheme_vanishingIdeal_finiteClosedPoints
    ⟨equimultipleLocus zst.toSubphase.H m, zst.toSubphase.isClosed⟩ zst.hzero

private theorem ZeroDimState.zeroDimIdeal_comap_ne_bot {m : ℕ} (hm : 2 ≤ m)
    (zst : ZeroDimState S m) :
    (zeroDimIdeal zst).comap zst.toSubphase.ι ≠ ⊥ :=
  comap_ne_bot_vanishingIdeal_of_subset_equimultipleLocus zst.toSubphase.H hm
    ⟨equimultipleLocus zst.toSubphase.H m, zst.toSubphase.isClosed⟩ Set.Subset.rfl

/-- Blow up the finite closed set `equimultipleLocus` of a `ZeroDimState`, yielding a
`SubphaseState` whose equimultiple curves are all regular, lie over the center, and have
pairwise disjoint closures. -/
private noncomputable def ZeroDimState.pointBlowup {m : ℕ} (hm : 2 ≤ m) (zst : ZeroDimState S m) :
    SubphaseState S m :=
  let st := zst.toSubphase
  let _ := st.H.isNoetherianW
  let _ := st.H.isRegularW
  let _ := st.H.isClosedImmersion
  let _ := st.H.isIntegralX
  let _ := st.hproper
  let Z : Closeds st.W := ⟨equimultipleLocus st.H m, st.isClosed⟩
  let I := zeroDimIdeal zst
  let _ : IsRegular I.subscheme := zst.isRegular_zeroDimIdeal
  let hI : I.comap st.ι ≠ ⊥ := zst.zeroDimIdeal_comap_ne_bot hm
  let hperm := permissible_vanishingIdeal_finiteClosedPoints st.H Z zst.hzero
  let hdisj := disjoint_equimultipleCurves_of_finitePointsBlowup st.H st.hEq (by omega) st.hmax
    st.isClosed zst.hzero hI
  let hreg := finitePointsBlowup_exceptional_curves_regular st.H st.hEq hm st.hmax Z zst.hzero
    Set.Subset.rfl
  { W := I.blowup
    X := (I.comap st.ι).blowup
    ι := I.blowupMap st.ι
    H := st.H.strictTransform I hI
    πS := I.blowupToBase ≫ st.πS
    hproper := inferInstance
    hEq := st.hEq.blowup I
    hregX := st.hregX.strictTransform st.H I hI
    hD := st.hD.strictTransform st.H I hI
    hmax := fun w' ↦
      (multAt_strictTransform_le_of_isRegular_subscheme st.H I hI hperm w').trans (st.hmax _)
    hregCurves := fun η' hη' ↦ by
      have hsupp : I.blowupToBase η' ∈ (I.support : Set st.W) := hdisj.1 η' hη'.1 hη'.2
      have hmemZ : I.blowupToBase η' ∈ (Z : Set st.W) := by
        rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hsupp
      exact hreg.1 η' hη' hmemZ }

private theorem ZeroDimState.pointBlowup_props {m : ℕ} (hm : 2 ≤ m) (zst : ZeroDimState S m) :
    (∀ η' ∈ equimultipleCurves (zst.pointBlowup hm).H m,
      (zeroDimIdeal zst).blowupToBase η' ∈ ((zeroDimIdeal zst).support : Set zst.toSubphase.W)) ∧
    PairwiseDisjointCurves (zst.pointBlowup hm).H m := by
  have _ : IsRegular (zeroDimIdeal zst).subscheme := zst.isRegular_zeroDimIdeal
  have hI : (zeroDimIdeal zst).comap zst.toSubphase.ι ≠ ⊥ := zst.zeroDimIdeal_comap_ne_bot hm
  have h := disjoint_equimultipleCurves_of_finitePointsBlowup zst.toSubphase.H zst.toSubphase.hEq
    (by omega) zst.toSubphase.hmax zst.toSubphase.isClosed zst.hzero hI
  exact ⟨fun η' hη' ↦ h.1 η' hη'.1 hη'.2, h.2⟩

end ZeroDimPointBlowup

/-! ### Section 3: Flattened Alternating Blowup State Machine -/

section FlattenedMachine

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [IsAdicComplete (maximalIdeal S) S]

/-- Mode of a single step in the flattened alternating blowup sequence: either a 0-dimensional
finite-points blowup (`.zeroDim`), or a regular curve blowup (`.curve`) with a remaining
`CurveSeq` back to a 0-dimensional state. -/
private inductive FlatMode {m : ℕ} (hm : 2 ≤ m) (st : SubphaseState S m) : Type (u + 1)
  | zeroDim (hzero : ∀ w ∈ equimultipleLocus st.H m, IsClosed ({w} : Set st.W)) :
      FlatMode hm st
  | curve {stEnd : SubphaseState S m}
      (hdisj : PairwiseDisjointCurves st.H m)
      (hzeroEnd : ∀ w ∈ equimultipleLocus stEnd.H m, IsClosed ({w} : Set stEnd.W))
      (η : st.W) (hη : η ∈ equimultipleCurves st.H m)
      (tail : CurveSeq hm (st.blowupCurve hm η hη) stEnd) : FlatMode hm st

/-- Bundled state of the flattened alternating blowup machine. -/
private structure FlatState (T : Type u) [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    [IsAdicComplete (maximalIdeal T) T] (m : ℕ) (hm : 2 ≤ m) where
  st : SubphaseState T m
  mode : FlatMode hm st

/-- Convert a `CurveSeq` ending at a 0-dimensional state into a `FlatMode` on its starting state. -/
private noncomputable def modeOfCurveSeq {m : ℕ} {hm : 2 ≤ m} {st₀ stEnd : SubphaseState S m}
    (hdisj : PairwiseDisjointCurves st₀.H m)
    (hzeroEnd : ∀ w ∈ equimultipleLocus stEnd.H m, IsClosed ({w} : Set stEnd.W))
    (cseq : CurveSeq hm st₀ stEnd) : FlatMode hm st₀ :=
  match cseq with
  | .nil _ => .zeroDim hzeroEnd
  | .cons η hη tail => .curve hdisj hzeroEnd η hη tail

/-- The ideal sheaf blown up at the current state of the flattened machine. -/
private noncomputable def FlatState.stepIdeal {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    fs.st.W.IdealSheafData :=
  match fs.mode with
  | .zeroDim hzero => zeroDimIdeal ⟨fs.st, hzero⟩
  | .curve _ _ η _ _ => curveIdeal η

private theorem FlatState.isRegular_stepIdeal {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    IsRegular fs.stepIdeal.subscheme := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero => exact ZeroDimState.isRegular_zeroDimIdeal ⟨st, hzero⟩
  | curve _ _ η hη _ => exact st.isRegular_curveIdeal hη

private theorem FlatState.stepIdeal_comap_ne_bot {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    fs.stepIdeal.comap fs.st.ι ≠ ⊥ := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero => exact ZeroDimState.zeroDimIdeal_comap_ne_bot hm ⟨st, hzero⟩
  | curve _ _ η hη _ => exact st.curveIdeal_comap_ne_bot hη

private theorem FlatState.stepIdeal_permissible {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    ∀ w ∈ (fs.stepIdeal.support : Set fs.st.W),
      fs.st.ι.ker.stalkIdeal w ≤ fs.stepIdeal.stalkIdeal w ^ multAt fs.st.H w := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero =>
    exact permissible_vanishingIdeal_finiteClosedPoints st.H
      ⟨equimultipleLocus st.H m, st.isClosed⟩ hzero
  | curve _ _ η hη _ =>
    have _ : IsRegular (curveIdeal η).subscheme := st.isRegular_curveIdeal hη
    exact (permissible_regularCurve_of_maxMult st.H st.hmax st.isClosed hη.2 hη.1).2.2.1

/-- One single blowup transition of the flattened machine. By construction, `(fs.step).st.W` is
definitionally `fs.stepIdeal.blowup`, `(fs.step).st.ι` is `fs.stepIdeal.blowupMap fs.st.ι`, and
`(fs.step).st.H` is `fs.st.H.strictTransform fs.stepIdeal fs.stepIdeal_comap_ne_bot`. -/
private noncomputable def FlatState.step {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    FlatState S m hm :=
  match fs with
  | ⟨st, .zeroDim hzero⟩ =>
    let zst : ZeroDimState S m := ⟨st, hzero⟩
    let stMid := zst.pointBlowup hm
    let hdisjMid := (zst.pointBlowup_props hm).2
    let hEx := exists_curveSeq_zeroDim hm stMid
    let stEnd := Classical.choose hEx
    let cseq := Classical.choose (Classical.choose_spec hEx)
    let hzeroEnd := Classical.choose_spec (Classical.choose_spec hEx)
    ⟨stMid, modeOfCurveSeq hdisjMid hzeroEnd cseq⟩
  | ⟨st, .curve hdisj hzeroEnd η hη tail⟩ =>
    let _ : IsRegular (curveIdeal η).subscheme := st.isRegular_curveIdeal hη
    let hdisj₁ : PairwiseDisjointCurves (st.blowupCurve hm η hη).H m :=
      (disjoint_equimultipleCurves_of_curveBlowup st.H st.hEq (by omega) st.hmax st.isClosed
        hdisj hη.2 hη.1 (st.curveIdeal_comap_ne_bot hη)).1
    ⟨st.blowupCurve hm η hη, modeOfCurveSeq hdisj₁ hzeroEnd tail⟩

/-- The blowup projection morphism `(fs.step).st.W ⟶ fs.st.W`. -/
private noncomputable def FlatState.stepProj {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    (fs.step).st.W ⟶ fs.st.W :=
  match fs with
  | ⟨st, .zeroDim hzero⟩ => (zeroDimIdeal ⟨st, hzero⟩).blowupToBase
  | ⟨_, .curve _ _ η _ _⟩ => (curveIdeal η).blowupToBase

private theorem FlatState.isProper_stepProj {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    IsProper fs.stepProj := by
  rcases fs with ⟨st, mode⟩
  have _ := st.H.isNoetherianW
  cases mode with
  | zeroDim hzero =>
    exact (zeroDimIdeal ⟨st, hzero⟩).isProper_blowupToBase_of_isLocallyNoetherian
  | curve _ _ η _ _ =>
    exact (curveIdeal η).isProper_blowupToBase_of_isLocallyNoetherian

private theorem FlatState.stepProj_maps_equimultipleLocus {m : ℕ} {hm : 2 ≤ m}
    (fs : FlatState S m hm) :
    fs.stepProj '' equimultipleLocus (fs.step).st.H m ⊆ equimultipleLocus fs.st.H m := by
  rintro _ ⟨w', hw', rfl⟩
  rcases fs with ⟨st, mode⟩
  have hperm := FlatState.stepIdeal_permissible ⟨st, mode⟩
  have _ : IsRegular (FlatState.stepIdeal ⟨st, mode⟩).subscheme :=
    FlatState.isRegular_stepIdeal ⟨st, mode⟩
  cases mode with
  | zeroDim hzero =>
    have _ : IsRegular (zeroDimIdeal ⟨st, hzero⟩).subscheme :=
      ZeroDimState.isRegular_zeroDimIdeal ⟨st, hzero⟩
    have hle := multAt_strictTransform_le_of_isRegular_subscheme st.H (zeroDimIdeal ⟨st, hzero⟩)
      (ZeroDimState.zeroDimIdeal_comap_ne_bot hm ⟨st, hzero⟩) hperm w'
    exact le_trans hw' hle
  | curve hdisj hzeroEnd η hη tail =>
    have _ : IsRegular (curveIdeal η).subscheme := st.isRegular_curveIdeal hη
    have hle := multAt_strictTransform_le_of_isRegular_subscheme st.H (curveIdeal η)
      (st.curveIdeal_comap_ne_bot hη) hperm w'
    exact le_trans hw' hle

private theorem FlatState.step_tower {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    IsEmbeddedBlowupTower (fs.step).st.H fs.st.H := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero =>
    have _ : IsRegular (zeroDimIdeal ⟨st, hzero⟩).subscheme :=
      ZeroDimState.isRegular_zeroDimIdeal ⟨st, hzero⟩
    exact .step (zeroDimIdeal ⟨st, hzero⟩) (ZeroDimState.zeroDimIdeal_comap_ne_bot hm ⟨st, hzero⟩)
      .refl
  | curve _ _ η hη _ =>
    have _ : IsRegular (curveIdeal η).subscheme := st.isRegular_curveIdeal hη
    exact .step (curveIdeal η) (st.curveIdeal_comap_ne_bot hη) .refl

/-- Number of curve blowups remaining before the next `.zeroDim` point-blowup state. -/
private noncomputable def FlatState.remainingCurves {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) :
    ℕ :=
  match fs.mode with
  | .zeroDim _ => 0
  | .curve _ _ _ _ tail => tail.length + 1

private theorem FlatState.isZeroDim_iff_remaining_zero {m : ℕ} {hm : 2 ≤ m}
    (fs : FlatState S m hm) :
    (∃ hzero, fs.mode = .zeroDim hzero) ↔ fs.remainingCurves = 0 := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero => exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hzero, rfl⟩⟩
  | curve _ _ _ _ tail =>
    simp [FlatState.remainingCurves]

private theorem FlatState.remainingCurves_step_lt {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm)
    (hpos : 0 < fs.remainingCurves) :
    (fs.step).remainingCurves < fs.remainingCurves := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim _ => simp [FlatState.remainingCurves] at hpos
  | curve hdisj hzeroEnd η hη tail =>
    cases tail with
    | nil _ =>
      dsimp only [FlatState.step, modeOfCurveSeq, FlatState.remainingCurves]
      exact Nat.zero_lt_succ _
    | cons η₁ hη₁ tail₁ =>
      dsimp only [FlatState.step, modeOfCurveSeq, FlatState.remainingCurves]
      exact Nat.lt_succ_self (tail₁.length + 1)

/-- Predicate holding iff `fs` is currently at a `.zeroDim` point-blowup state. -/
private def FlatState.isZeroDim {m : ℕ} {hm : 2 ≤ m} (fs : FlatState S m hm) : Prop :=
  ∃ hzero, fs.mode = .zeroDim hzero

/-- Starting from any `fs`, iterating `FlatState.step` reaches a `.zeroDim` state in finitely many
steps (`≤ fs.remainingCurves`). -/
private theorem exists_iterate_step_isZeroDim {m : ℕ} {hm : 2 ≤ m} :
    ∀ (k : ℕ) (fs : FlatState S m hm), fs.remainingCurves ≤ k →
      ∃ d : ℕ, (FlatState.step^[d] fs).isZeroDim := by
  intro k
  induction k with
  | zero =>
    intro fs hle
    exact ⟨0, (fs.isZeroDim_iff_remaining_zero).mpr (Nat.eq_zero_of_le_zero hle)⟩
  | succ k ih =>
    intro fs hle
    rcases Nat.eq_zero_or_pos fs.remainingCurves with h0 | hpos
    · exact ⟨0, (fs.isZeroDim_iff_remaining_zero).mpr h0⟩
    · have hlt := fs.remainingCurves_step_lt hpos
      obtain ⟨d, hd⟩ := ih fs.step (by omega)
      refine ⟨d + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

/-- At an active blowup step, any equimultiple curve `η'` whose closure contains `w'` maps into
`fs.stepIdeal.support`. -/
private theorem FlatState.step_active_support_comap {m : ℕ} {hm : 2 ≤ m}
    (fs : FlatState S m hm) {w' : fs.step.st.W}
    (hact : fs.stepProj w' ∈ (fs.stepIdeal.support : Set fs.st.W))
    {η' : fs.step.st.W} (hη' : η' ∈ equimultipleCurves fs.step.st.H m)
    (hw'_cl : w' ∈ closure ({η'} : Set fs.step.st.W)) :
    fs.stepProj η' ∈ (fs.stepIdeal.support : Set fs.st.W) := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero =>
    exact ((ZeroDimState.mk st hzero).pointBlowup_props hm).1 η' hη'
  | curve hdisj hzeroEnd η_c hη_c tail =>
    have _ : IsRegular (curveIdeal η_c).subscheme := st.isRegular_curveIdeal hη_c
    have hw_cl_c : (curveIdeal η_c).blowupToBase w' ∈ closure ({η_c} : Set st.W) := by
      have h1 : (curveIdeal η_c).blowupToBase w' ∈ ((curveIdeal η_c).support : Set st.W) := hact
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
    have hmap := (disjoint_equimultipleCurves_of_curveBlowup st.H st.hEq (by omega)
      st.hmax st.isClosed hdisj hη_c.2 hη_c.1 (st.curveIdeal_comap_ne_bot hη_c)).2
      η' hη'.1 hη'.2 w' hw'_cl hw_cl_c
    change (curveIdeal η_c).blowupToBase η' ∈ ((curveIdeal η_c).support : Set st.W)
    rw [hmap, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure rfl

/-- At a non-`.zeroDim` (curve) blowup step, every equimultiple curve `η'` maps to an equimultiple
curve in the base. -/
private theorem FlatState.step_noop_curve_image {m : ℕ} {hm : 2 ≤ m}
    (fs : FlatState S m hm) (hnot_zero : ¬ fs.isZeroDim)
    {η' : fs.step.st.W} (hη' : η' ∈ equimultipleCurves fs.step.st.H m) :
    fs.stepProj η' ∈ equimultipleCurves fs.st.H m := by
  rcases fs with ⟨st, mode⟩
  cases mode with
  | zeroDim hzero => exact absurd ⟨hzero, rfl⟩ hnot_zero
  | curve hdisj hzeroEnd η_c hη_c tail =>
    have _ : IsRegular (curveIdeal η_c).subscheme := st.isRegular_curveIdeal hη_c
    have hnv := notMem_equimultipleLocus_vertical_curveBlowup st.H (by omega) st.hmax
      st.isClosed hη_c.2 hη_c.1 (st.curveIdeal_comap_ne_bot hη_c) hη'.2 hη'.1
    exact ⟨hnv.2, hnv.1⟩

/-- At a non-active curve blowup step (`w ∉ fs.stepIdeal.support`), the stalk map induces a ring
isomorphism preserving both the hypersurface kernel and every pulled-back ideal sheaf. -/
private theorem FlatState.step_noop_stalkIso {m : ℕ} {hm : 2 ≤ m}
    (fs : FlatState S m hm) {w : fs.st.W} {w' : fs.step.st.W}
    (hw_eq : fs.stepProj w' = w)
    (hnot_act : w ∉ (fs.stepIdeal.support : Set fs.st.W))
    (hnot_zero : ¬ fs.isZeroDim) :
    ∃ e : fs.st.W.presheaf.stalk w ≃+* fs.step.st.W.presheaf.stalk w',
      (fs.st.ι.ker.stalkIdeal w).map e.toRingHom = fs.step.st.ι.ker.stalkIdeal w' ∧
      ∀ J : fs.st.W.IdealSheafData,
        (J.stalkIdeal w).map e.toRingHom = (J.comap fs.stepProj).stalkIdeal w' := by
  rcases fs with ⟨st, mode⟩
  have _ := st.H.isNoetherianW
  have _ := st.H.isClosedImmersion
  cases mode with
  | zeroDim hzero => exact absurd ⟨hzero, rfl⟩ hnot_zero
  | curve hdisj hzeroEnd η_c hη_c tail =>
    obtain ⟨e, -, he_ker, he_J⟩ :=
      stalkIso_of_notMem_support_of_eq st.ι (curveIdeal η_c) hw_eq hnot_act
    exact ⟨e, he_ker, he_J⟩

/-- At an active blowup step (`w ∈ fs.stepIdeal.support`), extract the exceptional generator `eMid`
together with either a closed-point blowup step or a 3D regular-curve blowup step at the stalks. -/
private theorem FlatState.step_active_chart_data {m : ℕ} {hm : 2 ≤ m}
    (fs : FlatState S m hm) {w : fs.st.W} {w' : fs.step.st.W}
    (hw_eq : fs.stepProj w' = w) (hw_mem : w ∈ equimultipleLocus fs.st.H m)
    (hw'_cl : IsClosed ({w'} : Set fs.step.st.W))
    (hact : w ∈ (fs.stepIdeal.support : Set fs.st.W))
    (hdim_w : ringKrullDim (fs.st.W.presheaf.stalk w) = 3)
    {f : fs.st.W.presheaf.stalk w} (hf : fs.st.ι.ker.stalkIdeal w = Ideal.span {f})
    {fMid : fs.step.st.W.presheaf.stalk w'}
    (hfMid : fs.step.st.ι.ker.stalkIdeal w' = Ideal.span {fMid}) :
    ∃ eMid : fs.step.st.W.presheaf.stalk w',
      (fs.stepIdeal.comap fs.stepProj).stalkIdeal w' = Ideal.span {eMid} ∧
      (fs.isZeroDim →
        IsPointBlowupStep m (stalkHomOfEq fs.stepProj hw_eq) f fMid eMid) ∧
      (¬ fs.isZeroDim →
        IsDim3CurveBlowupStep m (stalkHomOfEq fs.stepProj hw_eq)
          (fs.stepIdeal.stalkIdeal w) f fMid eMid) := by
  rcases fs with ⟨st, mode⟩
  have hmult : multAt st.H w = m := le_antisymm (st.hmax w) hw_mem
  cases mode with
  | zeroDim hzero =>
    have _ := st.H.isNoetherianW
    have _ : IsRegular (zeroDimIdeal ⟨st, hzero⟩).subscheme :=
      ZeroDimState.isRegular_zeroDimIdeal ⟨st, hzero⟩
    have hI_w : (zeroDimIdeal ⟨st, hzero⟩).stalkIdeal w =
        maximalIdeal (st.W.presheaf.stalk w) :=
      stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem _ hzero hw_mem
    obtain ⟨eMid, hstep, hExc⟩ := exists_pointStep_chart_data_of_eq st.H (zeroDimIdeal ⟨st, hzero⟩)
      (ZeroDimState.zeroDimIdeal_comap_ne_bot hm ⟨st, hzero⟩)
      hw_eq hw'_cl hI_w hdim_w hmult hf hfMid
    exact ⟨eMid, hExc, fun _ ↦ hstep, fun hnot ↦ absurd ⟨hzero, rfl⟩ hnot⟩
  | curve hdisj hzeroEnd η_c hη_c tail =>
    have _ : IsRegular (curveIdeal η_c).subscheme := st.isRegular_curveIdeal hη_c
    have _ : IsRegularLocalRing (st.W.presheaf.stalk w) :=
      st.H.isRegularW.isRegularLocalRing_stalk w
    have hperm := permissible_regularCurve_of_maxMult st.H st.hmax st.isClosed hη_c.2 hη_c.1
    have hw_supp : w ∈ ((curveIdeal η_c).support : Set st.W) := hact
    obtain ⟨hp_prime, hp_reg, hp_dim⟩ := hperm.2.2.2 w hw_supp hdim_w
    have _ : IsRegularLocalRing (st.W.presheaf.stalk w ⧸ (curveIdeal η_c).stalkIdeal w) := hp_reg
    have hp_sys :=
      exists_regularSystem_of_isRegularLocalRing_quotient_dim3 hdim_w
        ((curveIdeal η_c).stalkIdeal w) hp_dim
    have hf_p : f ∈ (curveIdeal η_c).stalkIdeal w ^ m := by
      have hle := hperm.2.2.1 w hw_supp
      rw [hf, hmult, Ideal.span_singleton_le_iff_mem] at hle
      exact hle
    obtain ⟨eMid, hstep, hExc⟩ := exists_curveStep_chart_data_of_eq st.H (curveIdeal η_c)
      (st.curveIdeal_comap_ne_bot hη_c) hw_eq hw'_cl rfl hdim_w hp_dim hp_sys hmult hf hf_p hfMid
    exact ⟨eMid, hExc, (fun ⟨_, hmode⟩ ↦ by cases hmode), fun _ ↦ hstep⟩

end FlattenedMachine

/-! ### Section 4: No-Op Contraction, Exceptional Tracking, and Multiplicity Descent -/

section ActiveChainExtraction

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [IsAdicComplete (maximalIdeal S) S]

/-- Greedy strictly increasing `Nat.find` enumeration of an unbounded predicate `P : ℕ → Prop`. -/
private noncomputable def greedyEnum (P : ℕ → Prop) [DecidablePred P]
    (hinf : ∀ N : ℕ, ∃ n > N, P n) : ℕ → ℕ :=
  Nat.rec 0 (fun _ prev ↦ Nat.find (hinf prev))

/-- Strong-induction surjectivity of `greedyEnum` onto all indices satisfying `P`. -/
private theorem exists_index_of_greedy_enum (P : ℕ → Prop) [DecidablePred P] (h0 : P 0)
    (hinf : ∀ N : ℕ, ∃ n > N, P n) :
    StrictMono (greedyEnum P hinf) ∧ (∀ k, P (greedyEnum P hinf k)) ∧
    (∀ k j, greedyEnum P hinf k < j → j < greedyEnum P hinf (k + 1) → ¬ P j) ∧
    (∀ n, P n → ∃ k, greedyEnum P hinf k = n) := by
  have henum_succ : ∀ k, greedyEnum P hinf (k + 1) = Nat.find (hinf (greedyEnum P hinf k)) :=
    fun _ ↦ rfl
  have hstep_lt : ∀ k, greedyEnum P hinf k < greedyEnum P hinf (k + 1) := fun k ↦
    (Nat.find_spec (hinf (greedyEnum P hinf k))).1
  have hstrict : StrictMono (greedyEnum P hinf) := strictMono_nat_of_lt_succ hstep_lt
  have hP : ∀ k, P (greedyEnum P hinf k) := fun k ↦ by
    cases k with
    | zero => exact h0
    | succ k => exact (Nat.find_spec (hinf (greedyEnum P hinf k))).2
  have hgap : ∀ k j, greedyEnum P hinf k < j → j < greedyEnum P hinf (k + 1) → ¬ P j :=
    fun k j hlt1 hlt2 hPj ↦ Nat.find_min (hinf (greedyEnum P hinf k)) hlt2 ⟨hlt1, hPj⟩
  have hsurj : ∀ n, P n → ∃ k, greedyEnum P hinf k = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hPn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, rfl⟩
      · have hfin : {m : ℕ | m < n ∧ P m}.Finite :=
          (Set.finite_lt_nat n).subset fun m hm ↦ hm.1
        have hne : {m : ℕ | m < n ∧ P m}.Nonempty := ⟨0, hpos, h0⟩
        let m := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
        have hm_mem : m < n ∧ P m := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
        obtain ⟨k, hk⟩ := ih m hm_mem.1 hm_mem.2
        have hle : greedyEnum P hinf (k + 1) ≤ n := by
          rw [henum_succ]
          exact Nat.find_min' (hinf (greedyEnum P hinf k)) ⟨hk ▸ hm_mem.1, hPn⟩
        have hge : n ≤ greedyEnum P hinf (k + 1) := by
          by_contra hlt
          push Not at hlt
          have hmem' : greedyEnum P hinf (k + 1) ∈ hfin.toFinset :=
            hfin.mem_toFinset.mpr ⟨hlt, hP (k + 1)⟩
          have hle_m := Finset.le_max' _ _ hmem'
          have hgt_m : m < greedyEnum P hinf (k + 1) := hk ▸ hstep_lt k
          omega
        exact ⟨k + 1, le_antisymm hle hge⟩
  exact ⟨hstrict, hP, hgap, hsurj⟩

/-- **Multiplicity Descent from Active-Chain Termination**: starting from any `SubphaseState S m`
(`2 ≤ m`) over a complete Noetherian local ring `S`, given a theorem `hno_chain` ruling out
infinite active 3D equimultiple blowup chains (with infinitely many point blowups, no equimultiple
algebraic or formal curves at point blowups, and exceptional-divisor containment at every curve
blowup), there exists a finite embedded blowup tower `IsEmbeddedBlowupTower st₁.H st₀.H` strictly
lowering maximal multiplicity below `m`. -/
theorem exists_embeddedBlowupTower_empty_equimultipleLocus_of_no_chain
    {m : ℕ} (hm : 2 ≤ m) (st₀ : SubphaseState S m)
    (hno_chain : ∀ (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
      (_ : ∀ n, ringKrullDim (A n) = 3)
      (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
      (f : ∀ n, A n)
      (_ : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m)
      (_ : ∀ n, Prime (f n))
      (_ : ∀ n, ∃ E : Derivation ℤ (A n) (A n), E (f n) ∉ Ideal.span {f n})
      (_ : ∀ n (p : Ideal (A n)) [p.IsPrime], ringKrullDim (A n ⧸ p) = 1 →
        TauCeti.Ring.IsN1 (A n ⧸ p))
      (_ : ∀ n (w : AdicCompletion (maximalIdeal (A n)) (A n)),
        Prime w → ¬ w ^ m ∣ AdicCompletion.of (maximalIdeal (A n)) (A n) (f n))
      (isPt : ℕ → Prop)
      (_ : isPt 0)
      (_ : ∀ N : ℕ, ∃ n ≥ N, isPt n)
      (_ : ∀ n, isPt n → ∀ (p : Ideal (A n)) [p.IsPrime], ringKrullDim (A n ⧸ p) = 1 →
        algebraMap (A n) (Localization.AtPrime p) (f n) ∉
          (p.map (algebraMap (A n) (Localization.AtPrime p))) ^ m)
      (_ : ∀ n, isPt n →
        ∀ (q : Ideal (AdicCompletion (maximalIdeal (A n)) (A n))) [q.IsPrime], q.height = 2 →
        AdicCompletion.of (maximalIdeal (A n)) (A n) (f n) ∉ q ^ m)
      (excNext : ∀ n, A (n + 1))
      (_ : ∀ n, isPt n → IsPointBlowupStep m (φ n) (f n) (f (n + 1)) (excNext n))
      (curveCenter : ∀ n, ¬ isPt n → Ideal (A n))
      (_ : ∀ n (hn : ¬ isPt n),
        IsDim3CurveBlowupStep m (φ n) (curveCenter n hn) (f n) (f (n + 1)) (excNext n))
      (_ : ∀ k (hk : ¬ isPt (k + 1)), excNext k ∈ curveCenter (k + 1) hk),
      False) :
    ∃ (st₁ : SubphaseState S m),
      IsEmbeddedBlowupTower st₁.H st₀.H ∧
      ∀ w : st₁.W, multAt st₁.H w < m := by
  classical
  -- Eliminate all initial equimultiple curves to reach a `ZeroDimState`.
  obtain ⟨stZ, seq0, hzero0⟩ := exists_curveSeq_zeroDim hm st₀
  let fs0 : FlatState S m hm := ⟨stZ, .zeroDim hzero0⟩
  let fs : ℕ → FlatState S m hm := fun n ↦ FlatState.step^[n] fs0
  have hfs_succ : ∀ n, fs (n + 1) = (fs n).step := fun n ↦ Function.iterate_succ_apply' _ n fs0
  have htower_fs : ∀ n, IsEmbeddedBlowupTower (fs n).st.H st₀.H := by
    intro n
    induction n with
    | zero => exact seq0.toTower
    | succ n ih =>
      rw [hfs_succ n]
      exact IsEmbeddedBlowupTower.trans (fs n).step_tower ih
  by_cases hex : ∃ n : ℕ, equimultipleLocus (fs n).st.H m = ∅
  · obtain ⟨n, hemp⟩ := hex
    refine ⟨(fs n).st, htower_fs n, fun w ↦ ?_⟩
    by_contra hge
    have hmem : w ∈ equimultipleLocus (fs n).st.H m := by
      rw [mem_equimultipleLocus_iff]; omega
    rw [hemp] at hmem
    exact hmem
  · exfalso
    push Not at hex
    -- Define `fs'` by `Nat.rec` so `fs' (n + 1) = (fs' n).step` holds definitionally (`rfl`).
    let fs' : ℕ → FlatState S m hm := Nat.rec fs0 (fun _ prev ↦ prev.step)
    have hfs_eq : ∀ n, fs' n = fs n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg FlatState.step ih).trans (hfs_succ n).symm
    let W' : ℕ → Scheme.{u} := fun n ↦ (fs' n).st.W
    let _ : ∀ n, IsNoetherian (W' n) := fun n ↦ (fs' n).st.H.isNoetherianW
    let π : ∀ n, W' (n + 1) ⟶ W' n := fun n ↦ (fs' n).stepProj
    let _ : ∀ n, IsProper (π n) := fun n ↦ (fs' n).isProper_stepProj
    have hne' : ∀ n, (equimultipleLocus (fs' n).st.H m).Nonempty := fun n ↦
      hfs_eq n ▸ hex n
    obtain ⟨w, hw_mem, hw_cl, hw_proj⟩ := exists_infinite_closedPoint_chain_scheme W' π
      (fun n ↦ equimultipleLocus (fs' n).st.H m)
      (fun n ↦ (fs' n).st.isClosed)
      hne'
      (fun n ↦ (fs' n).stepProj_maps_equimultipleLocus)
    -- Active step predicate: `w n ∈ (fs' n).stepIdeal.support`.
    let isActive : ℕ → Prop := fun n ↦ w n ∈ ((fs' n).stepIdeal.support : Set (fs' n).st.W)
    have hzero_active : ∀ n, (fs' n).isZeroDim → isActive n := by
      rintro n ⟨hzero, hmode⟩
      change w n ∈ ((fs' n).stepIdeal.support : Set (fs' n).st.W)
      have hsupp : ((fs' n).stepIdeal.support : Set (fs' n).st.W) =
          equimultipleLocus (fs' n).st.H m := by
        dsimp only [FlatState.stepIdeal]
        rw [hmode]
        exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
      rw [hsupp]
      exact hw_mem n
    have hisActive0 : isActive 0 := hzero_active 0 ⟨hzero0, rfl⟩
    have hinf_zero : ∀ N : ℕ, ∃ n > N, (fs' n).isZeroDim := by
      intro N
      obtain ⟨d, hd⟩ := exists_iterate_step_isZeroDim (fs' (N + 1)).remainingCurves (fs' (N + 1))
        le_rfl
      refine ⟨N + 1 + d, by omega, ?_⟩
      have hiter : ∀ j : ℕ, FlatState.step^[j] (fs' (N + 1)) = fs' (N + 1 + j) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih]; rfl
      rwa [← hiter d]
    have hinf_active : ∀ N : ℕ, ∃ n > N, isActive n := fun N ↦ by
      obtain ⟨n, hgt, hz⟩ := hinf_zero N
      exact ⟨n, hgt, hzero_active n hz⟩
    -- Strictly increasing greedy enumeration of all active steps.
    let activeIdx : ℕ → ℕ := greedyEnum isActive hinf_active
    obtain ⟨hact_mono, hact_is, hact_gap, hact_surj⟩ :=
      exists_index_of_greedy_enum isActive hisActive0 hinf_active
    -- Accumulated exceptional divisor ideal sheaf `E_acc n` on `(fs' n).st.W`.
    let E_acc : ∀ n : ℕ, (fs' n).st.W.IdealSheafData :=
      Nat.rec ⊤
        (fun n prev ↦
          if isActive n then
            (fs' n).stepIdeal.comap (fs' n).stepProj
          else
            prev.comap (fs' n).stepProj)
    have hE_acc_active : ∀ n : ℕ, isActive n →
        E_acc (n + 1) = (fs' n).stepIdeal.comap (fs' n).stepProj := fun n hn ↦ by
      simp [E_acc, hn]
    have hE_acc_noop : ∀ n : ℕ, ¬ isActive n →
        E_acc (n + 1) = (E_acc n).comap (fs' n).stepProj := fun n hn ↦ by
      simp [E_acc, hn]
    -- Key invariant: for `0 < n`, every equimultiple curve containing `w n` lies in `E_acc n`.
    have hE_acc_supp : ∀ n : ℕ, 0 < n → ∀ η' ∈ equimultipleCurves (fs' n).st.H m,
        w n ∈ closure ({η'} : Set (fs' n).st.W) →
        η' ∈ ((E_acc n).support : Set (fs' n).st.W) := by
      intro n
      induction n with
      | zero =>
        intro hpos
        exact absurd hpos (Nat.lt_irrefl 0)
      | succ n ih =>
        intro _ η' hη' hw'_cl_η'
        by_cases hact : isActive n
        · rw [hE_acc_active n hact, Scheme.IdealSheafData.support_comap]
          have hact' : (fs' n).stepProj (w (n + 1)) ∈
              ((fs' n).stepIdeal.support : Set (fs' n).st.W) :=
            (hw_proj n).symm ▸ hact
          exact (fs' n).step_active_support_comap hact' hη' hw'_cl_η'
        · rw [hE_acc_noop n hact, Scheme.IdealSheafData.support_comap]
          have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hact (h0 ▸ hisActive0)
          have hnot_zero : ¬ (fs' n).isZeroDim := fun hz ↦ hact (hzero_active n hz)
          have hη'_cur := (fs' n).step_noop_curve_image hnot_zero hη'
          have hw_cl_img : w n ∈ closure ({(fs' n).stepProj η'} : Set (fs' n).st.W) := by
            have hsp : η' ⤳ w (n + 1) := specializes_iff_mem_closure.mpr hw'_cl_η'
            have hsp' := hsp.map (fs' n).stepProj.continuous
            rw [hw_proj n] at hsp'
            exact specializes_iff_mem_closure.mp hsp'
          exact ih hn_pos ((fs' n).stepProj η') hη'_cur hw_cl_img
    -- Contraction of no-op intervals `[m₁ + 1, m₁ + 1 + d]`:
    have hnoop_iso : ∀ (m₁ d : ℕ),
        (∀ j, m₁ + 1 ≤ j → j < m₁ + 1 + d → ¬ isActive j) →
        ∃ e : (fs' (m₁ + 1)).st.W.presheaf.stalk (w (m₁ + 1)) ≃+*
            (fs' (m₁ + 1 + d)).st.W.presheaf.stalk (w (m₁ + 1 + d)),
          ((fs' (m₁ + 1)).st.ι.ker.stalkIdeal (w (m₁ + 1))).map e.toRingHom =
            (fs' (m₁ + 1 + d)).st.ι.ker.stalkIdeal (w (m₁ + 1 + d)) ∧
          ((E_acc (m₁ + 1)).stalkIdeal (w (m₁ + 1))).map e.toRingHom =
            (E_acc (m₁ + 1 + d)).stalkIdeal (w (m₁ + 1 + d)) := by
      intro m₁ d
      induction d with
      | zero =>
        intro _
        exact ⟨RingEquiv.refl _, by simp, by simp⟩
      | succ d ih =>
        intro hgap_d
        obtain ⟨e₁, he₁_ker, he₁_E⟩ := ih fun j hj1 hj2 ↦ hgap_d j hj1 (by omega)
        have hnot_act : ¬ isActive (m₁ + 1 + d) := hgap_d (m₁ + 1 + d) (by omega) (by omega)
        have hnot_zero : ¬ (fs' (m₁ + 1 + d)).isZeroDim :=
          fun hz ↦ hnot_act (hzero_active (m₁ + 1 + d) hz)
        obtain ⟨e₂, he₂_ker, he₂_J⟩ := (fs' (m₁ + 1 + d)).step_noop_stalkIso
          (hw_proj (m₁ + 1 + d)) hnot_act hnot_zero
        have he₂_E : ((E_acc (m₁ + 1 + d)).stalkIdeal (w (m₁ + 1 + d))).map e₂.toRingHom =
            (E_acc (m₁ + 1 + d + 1)).stalkIdeal (w (m₁ + 1 + d + 1)) := by
          rw [hE_acc_noop (m₁ + 1 + d) hnot_act]
          exact he₂_J (E_acc (m₁ + 1 + d))
        refine ⟨e₁.trans e₂, ?_, ?_⟩
        · change ((fs' (m₁ + 1)).st.ι.ker.stalkIdeal (w (m₁ + 1))).map
              (e₂.toRingHom.comp e₁.toRingHom) = _
          rw [← Ideal.map_map, he₁_ker, he₂_ker]; rfl
        · change ((E_acc (m₁ + 1)).stalkIdeal (w (m₁ + 1))).map
              (e₂.toRingHom.comp e₁.toRingHom) = _
          rw [← Ideal.map_map, he₁_E, he₂_E]; rfl
    -- Helper: extract `eNoop` between `activeIdx k + 1` and `activeIdx (k + 1)`.
    have hnoop_between : ∀ k : ℕ,
        ∃ e : (fs' (activeIdx k + 1)).st.W.presheaf.stalk (w (activeIdx k + 1)) ≃+*
            (fs' (activeIdx (k + 1))).st.W.presheaf.stalk (w (activeIdx (k + 1))),
          ((fs' (activeIdx k + 1)).st.ι.ker.stalkIdeal (w (activeIdx k + 1))).map e.toRingHom =
            (fs' (activeIdx (k + 1))).st.ι.ker.stalkIdeal (w (activeIdx (k + 1))) ∧
          ((E_acc (activeIdx k + 1)).stalkIdeal (w (activeIdx k + 1))).map e.toRingHom =
            (E_acc (activeIdx (k + 1))).stalkIdeal (w (activeIdx (k + 1))) := by
      intro k
      have hlt : activeIdx k < activeIdx (k + 1) := hact_mono (Nat.lt_succ_self k)
      let d := activeIdx (k + 1) - (activeIdx k + 1)
      have hd_eq : activeIdx k + 1 + d = activeIdx (k + 1) := by omega
      obtain ⟨e, he_ker, he_E⟩ := hnoop_iso (activeIdx k) d fun j hj1 hj2 ↦
        hact_gap k j (by dsimp only [activeIdx] at hj1; omega)
          (by dsimp only [activeIdx] at hd_eq hj2; omega)
      have htrans : ∀ (n₂ : ℕ) (hn₂ : activeIdx k + 1 + d = n₂),
          ∃ e : (fs' (activeIdx k + 1)).st.W.presheaf.stalk (w (activeIdx k + 1)) ≃+*
              (fs' n₂).st.W.presheaf.stalk (w n₂),
            ((fs' (activeIdx k + 1)).st.ι.ker.stalkIdeal (w (activeIdx k + 1))).map e.toRingHom =
              (fs' n₂).st.ι.ker.stalkIdeal (w n₂) ∧
            ((E_acc (activeIdx k + 1)).stalkIdeal (w (activeIdx k + 1))).map e.toRingHom =
              (E_acc n₂).stalkIdeal (w n₂) := by
        intro n₂ hn₂
        subst hn₂
        exact ⟨e, he_ker, he_E⟩
      exact htrans (activeIdx (k + 1)) hd_eq
    -- Assemble the contracted active 3D regular local ring chain!
    let A : ℕ → Type u := fun k ↦ (fs' (activeIdx k)).st.W.presheaf.stalk (w (activeIdx k))
    let _ : ∀ k, CommRing (A k) := fun _ ↦ inferInstance
    let _ : ∀ k, IsRegularLocalRing (A k) := fun k ↦
      (fs' (activeIdx k)).st.H.isRegularW.isRegularLocalRing_stalk (w (activeIdx k))
    have hdim : ∀ k, ringKrullDim (A k) = 3 := fun k ↦
      (fs' (activeIdx k)).st.hEq (w (activeIdx k)) (hw_cl (activeIdx k))
    let f : ∀ k, A k := fun k ↦
      Classical.choose ((fs' (activeIdx k)).st.H.locallyPrincipal (w (activeIdx k)))
    have hf : ∀ k, (fs' (activeIdx k)).st.ι.ker.stalkIdeal (w (activeIdx k)) =
        Ideal.span {f k} := fun k ↦
      Classical.choose_spec ((fs' (activeIdx k)).st.H.locallyPrincipal (w (activeIdx k)))
    have hord : ∀ k, f k ≠ 0 ∧ ordMax (f k) = m := fun k ↦ by
      have hf0 : f k ≠ 0 := fun h0 ↦
        (fs' (activeIdx k)).st.H.ker_stalkIdeal_ne_bot (w (activeIdx k))
          (by rw [hf k, h0, Ideal.span_singleton_zero])
      have hmult : multAt (fs' (activeIdx k)).st.H (w (activeIdx k)) = m :=
        le_antisymm ((fs' (activeIdx k)).st.hmax _) (hw_mem (activeIdx k))
      have h1 := multAt_eq_ordMax (fs' (activeIdx k)).st.H (w (activeIdx k)) (hf k)
      exact ⟨hf0, h1.symm.trans hmult⟩
    have hw_range : ∀ k, w (activeIdx k) ∈ Set.range (fs' (activeIdx k)).st.ι := fun k ↦
      (one_le_multAt_iff (fs' (activeIdx k)).st.H (w (activeIdx k))).mp
        (le_trans (by omega) (hw_mem (activeIdx k)))
    have hprime : ∀ k, Prime (f k) := fun k ↦ by
      have _ := (fs' (activeIdx k)).st.H.isIntegralX
      have _ := (fs' (activeIdx k)).st.H.isClosedImmersion
      exact (Ideal.span_singleton_prime (hord k).1).mp
        (hf k ▸ isPrime_stalkIdeal_of_mem_range (fs' (activeIdx k)).st.ι (hw_range k))
    have hder : ∀ k, ∃ E : Derivation ℤ (A k) (A k), E (f k) ∉ Ideal.span {f k} := fun k ↦
      (fs' (activeIdx k)).st.hD (w (activeIdx k)) (hw_range k) (f k) (hf k)
    have hN1 : ∀ k (p : Ideal (A k)) [p.IsPrime], ringKrullDim (A k ⧸ p) = 1 →
        TauCeti.Ring.IsN1 (A k ⧸ p) := by
      intro k p _ hp_dim
      have _ := (fs' (activeIdx k)).st.H.isNoetherianW
      have _ := (fs' (activeIdx k)).st.H.isRegularW
      have _ := (fs' (activeIdx k)).st.hproper
      exact isN1_quotient_prime_of_isProper_specComplete (fs' (activeIdx k)).st.H.dimW
        (fs' (activeIdx k)).st.πS (hdim k) p hp_dim
    have hnpow : ∀ k (w_hat : AdicCompletion (maximalIdeal (A k)) (A k)),
        Prime w_hat → ¬ w_hat ^ m ∣ AdicCompletion.of (maximalIdeal (A k)) (A k) (f k) := by
      intro k w_hat hw_hat
      obtain ⟨E, hEf⟩ := hder k
      have hf_not : f k ∉ maximalIdeal (A k) ^ (m + 1) :=
        (congrArg (fun t : ℕ ↦ f k ∉ maximalIdeal (A k) ^ (t + 1)) (hord k).2).mp
          (notMem_maximalIdeal_pow_ordMax_succ (hord k).1)
      exact not_prime_pow_dvd_adicCompletion (hprime k) hEf hm hf_not w_hat hw_hat
    -- Transition maps `φ k : A k →+* A (k + 1)` via active step `activeIdx k` and `eNoop k`.
    let eNoop : ∀ k, (fs' (activeIdx k + 1)).st.W.presheaf.stalk (w (activeIdx k + 1)) ≃+*
        A (k + 1) := fun k ↦ Classical.choose (hnoop_between k)
    have heNoop_ker : ∀ k,
        ((fs' (activeIdx k + 1)).st.ι.ker.stalkIdeal (w (activeIdx k + 1))).map
          (eNoop k).toRingHom =
          (fs' (activeIdx (k + 1))).st.ι.ker.stalkIdeal (w (activeIdx (k + 1))) := fun k ↦
      (Classical.choose_spec (hnoop_between k)).1
    have heNoop_E : ∀ k,
        ((E_acc (activeIdx k + 1)).stalkIdeal (w (activeIdx k + 1))).map (eNoop k).toRingHom =
          (E_acc (activeIdx (k + 1))).stalkIdeal (w (activeIdx (k + 1))) := fun k ↦
      (Classical.choose_spec (hnoop_between k)).2
    let φ : ∀ k, A k →+* A (k + 1) := fun k ↦
      (eNoop k).toRingHom.comp (stalkHomOfEq (fs' (activeIdx k)).stepProj (hw_proj (activeIdx k)))
    have hloc : ∀ k, IsLocalHom (φ k) := fun k ↦ by
      have h1 := isLocalHom_stalkHomOfEq (fs' (activeIdx k)).stepProj (hw_proj (activeIdx k))
      refine ⟨fun a ha ↦ ?_⟩
      have h2 : IsUnit ((stalkHomOfEq (fs' (activeIdx k)).stepProj (hw_proj (activeIdx k))) a) := by
        have h3 := ha.map (eNoop k).symm.toRingHom
        rwa [show (eNoop k).symm.toRingHom (φ k a) =
            (stalkHomOfEq (fs' (activeIdx k)).stepProj (hw_proj (activeIdx k))) a from
          (eNoop k).symm_apply_apply _] at h3
      exact h1.map_nonunit a h2
    let _ := hloc
    let isPt : ℕ → Prop := fun k ↦ (fs' (activeIdx k)).isZeroDim
    have hisPt0 : isPt 0 := ⟨hzero0, rfl⟩
    have hinf_pt : ∀ N : ℕ, ∃ k ≥ N, isPt k := by
      intro N
      obtain ⟨n, hgt, hz⟩ := hinf_zero (activeIdx N)
      obtain ⟨k, hk⟩ := hact_surj n (hzero_active n hz)
      have hk_ge : N ≤ k := hact_mono.le_iff_le.mp (by dsimp only [activeIdx] at hgt; omega)
      refine ⟨k, hk_ge, ?_⟩
      change (fs' (activeIdx k)).isZeroDim
      rw [show activeIdx k = n from hk]
      exact hz
    have hnoCurve : ∀ k, isPt k → ∀ (p : Ideal (A k)) [p.IsPrime], ringKrullDim (A k ⧸ p) = 1 →
        algebraMap (A k) (Localization.AtPrime p) (f k) ∉
          (p.map (algebraMap (A k) (Localization.AtPrime p))) ^ m := by
      rintro k ⟨hzero, -⟩ p _ hp_dim
      exact no_heightTwo_equimultiple_of_zeroDim (fs' (activeIdx k)).st.H hzero (hf k) p hp_dim
    have hnoFormalCurve : ∀ k, isPt k →
        ∀ (q : Ideal (AdicCompletion (maximalIdeal (A k)) (A k))) [q.IsPrime], q.height = 2 →
        AdicCompletion.of (maximalIdeal (A k)) (A k) (f k) ∉ q ^ m := by
      intro k hk q _ hq_ht hfq
      obtain ⟨E, hEf⟩ := hder k
      obtain ⟨p, hp_prime, hp_dim, hfp⟩ :=
        exists_heightTwo_equimultiple_of_formal_mem_pow (hdim k) (hprime k) hEf hm
          (fun p _ hp_d ↦ hN1 k p hp_d) hq_ht hfq
      exact hnoCurve k hk p hp_dim hfp
    -- Extract the raw active step generator `eMid k` and chart data at each active step `k`.
    have hraw_step : ∀ k : ℕ, ∃ eMid :
          (fs' (activeIdx k + 1)).st.W.presheaf.stalk (w (activeIdx k + 1)),
        (E_acc (activeIdx k + 1)).stalkIdeal (w (activeIdx k + 1)) = Ideal.span {eMid} ∧
        (isPt k → IsPointBlowupStep m (φ k) (f k) (f (k + 1)) (eNoop k eMid)) ∧
        (¬ isPt k → IsDim3CurveBlowupStep m (φ k)
          ((fs' (activeIdx k)).stepIdeal.stalkIdeal (w (activeIdx k)))
          (f k) (f (k + 1)) (eNoop k eMid)) := by
      intro k
      let n := activeIdx k
      have hact_n : isActive n := hact_is k
      have hE_n : E_acc (n + 1) = (fs' n).stepIdeal.comap (fs' n).stepProj :=
        hE_acc_active n hact_n
      obtain ⟨fMid, hfMid⟩ := (fs' (n + 1)).st.H.locallyPrincipal (w (n + 1))
      have hmap_f : (Ideal.span {fMid}).map (eNoop k).toRingHom = Ideal.span {f (k + 1)} := by
        rw [← hfMid, heNoop_ker k, hf (k + 1)]
      have _ : IsRegularLocalRing (A (k + 1)) :=
        (fs' (activeIdx (k + 1))).st.H.isRegularW.isRegularLocalRing_stalk (w (activeIdx (k + 1)))
      obtain ⟨v, hv, hv_eq⟩ := exists_isUnit_mul_of_map_span_eq' (eNoop k) (hord (k + 1)).1 hmap_f
      obtain ⟨eMid, hExcMid, hptMid, hcurMid⟩ := (fs' n).step_active_chart_data
        (hw_proj n) (hw_mem n) (hw_cl (n + 1)) hact_n (hdim k) (hf k) hfMid
      exact ⟨eMid, hE_n.symm ▸ hExcMid,
        fun hpt ↦ (hptMid hpt).comp_equiv_right (eNoop k) hv hv_eq,
        fun hnot ↦ (hcurMid hnot).comp_equiv_right (eNoop k) hv hv_eq⟩
    let eMid : ∀ k, (fs' (activeIdx k + 1)).st.W.presheaf.stalk (w (activeIdx k + 1)) :=
      fun k ↦ Classical.choose (hraw_step k)
    have hE_eMid : ∀ k, (E_acc (activeIdx k + 1)).stalkIdeal (w (activeIdx k + 1)) =
        Ideal.span {eMid k} := fun k ↦ (Classical.choose_spec (hraw_step k)).1
    let excNext : ∀ k, A (k + 1) := fun k ↦ eNoop k (eMid k)
    have hstep_pt : ∀ k, isPt k →
        IsPointBlowupStep m (φ k) (f k) (f (k + 1)) (excNext k) := fun k ↦
      (Classical.choose_spec (hraw_step k)).2.1
    let curveCenter : ∀ k, ¬ isPt k → Ideal (A k) := fun k _ ↦
      (fs' (activeIdx k)).stepIdeal.stalkIdeal (w (activeIdx k))
    have hstep_cur : ∀ k (hk : ¬ isPt k),
        IsDim3CurveBlowupStep m (φ k) (curveCenter k hk) (f k) (f (k + 1)) (excNext k) :=
      fun k hk ↦ (Classical.choose_spec (hraw_step k)).2.2 hk
    have hE_excNext : ∀ k,
        (E_acc (activeIdx (k + 1))).stalkIdeal (w (activeIdx (k + 1))) =
          Ideal.span {excNext k} := fun k ↦ by
      rw [← heNoop_E k, hE_eMid k, Ideal.map_span, Set.image_singleton]
      rfl
    have hexc_mem : ∀ j (hj : ¬ isPt (j + 1)), excNext j ∈ curveCenter (j + 1) hj := by
      intro j hj
      have hpos : 0 < activeIdx (j + 1) :=
        lt_of_le_of_lt (Nat.zero_le _) (hact_mono (Nat.lt_succ_self j))
      have hle_step : (E_acc (activeIdx (j + 1))).stalkIdeal (w (activeIdx (j + 1))) ≤
          curveCenter (j + 1) hj := by
        dsimp only [curveCenter]
        rcases hmode : (fs' (activeIdx (j + 1))).mode with
          hzero | ⟨hdisj, hzeroEnd, η_c, hη_c, tail⟩
        · exact absurd ⟨hzero, hmode⟩ hj
        · have hstep_eq : (fs' (activeIdx (j + 1))).stepIdeal = curveIdeal η_c := by
            dsimp only [FlatState.stepIdeal]; rw [hmode]
          rw [hstep_eq]
          have hw_cl_ηc : w (activeIdx (j + 1)) ∈
              closure ({η_c} : Set (fs' (activeIdx (j + 1))).st.W) := by
            have h1 : w (activeIdx (j + 1)) ∈
                ((curveIdeal η_c).support : Set (fs' (activeIdx (j + 1))).st.W) := by
              rw [← hstep_eq]; exact hact_is (j + 1)
            rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
          have hη_supp := hE_acc_supp (activeIdx (j + 1)) hpos η_c hη_c hw_cl_ηc
          exact stalkIdeal_le_curveIdeal_of_mem_support (E_acc (activeIdx (j + 1)))
            hη_supp hw_cl_ηc
      exact hle_step (by rw [hE_excNext j]; exact Ideal.subset_span rfl)
    exact hno_chain A hdim φ f hord hprime hder hN1 hnpow isPt hisPt0 hinf_pt
      hnoCurve hnoFormalCurve excNext hstep_pt curveCenter hstep_cur hexc_mem

end ActiveChainExtraction

end PaperLib.AlgebraicGeometry
