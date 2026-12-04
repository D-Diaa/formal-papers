/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ArtinTowerKoszul
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.Kaehler.Hypersurface
public import TauCeti.RingTheory.LocalRing.Coordinates
public import TauCeti.RingTheory.Node.Cotangent.Basic
public import TauCeti.RingTheory.Node.Hessian
public import TauCeti.RingTheory.Node.Hypersurface
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Smooth.Jacobian
public import TauCeti.RingTheory.Smooth.Regular
public import TauCeti.RingTheory.Syntomic.FittingIdeal
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# Local LCI structure of nodal curves in affine space

This module provides the local complete-intersection presentations for nodal curves in `𝔸ʳ`:

1. Regular sequences in regular local rings from linear independence modulo `𝔪²`.
2. Formal-smoothness kernel comparison (`ideal_eq_span_of_formallySmooth_quotient`), yielding
   complete-intersection generators at both smooth points and nodes.
3. Explicit local LCI presentations at smooth points (`local_lci_smooth_of_fittingIdeal_eq_top`)
   and nodes (`local_lci_node_of_fittingIdeal_ne_top`) of affine curve charts in `𝔸ʳ`, with the
   nodal equation already lying in `(y₀, y₁)²` in the ambient local ring `Q`.
4. `isLocallyRegularIdeal_of_nodal`: every affine chart of a nodal curve in `𝔸ʳ` is defined by a
   locally regular ideal.
-/

@[expose] public section

noncomputable section

open IsLocalRing KaehlerDifferential Module TensorProduct TauCeti

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

/-! ### Section 1: Regular sequences in regular local rings -/

/-- Auxiliary equivalence `QuotSMulTop r R ≃ₗ[R ⧸ (r)] R ⧸ (r)`. -/
private def quotSMulTopEquivQuotSpan {R : Type*} [CommRing R] (r : R) :
    QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, smul_eq_mul,
      eq_comm])).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- Transfer a basis of Kähler differentials along an `R`-algebra isomorphism. -/
private def kaehlerBasisOfAlgEquiv {R A B ι : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (b : Module.Basis ι A Ω[A⁄R]) :
    Module.Basis ι B Ω[B⁄R] :=
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := .of_algebraMap_eq fun r => (e.commutes r).symm
  have _ : Algebra.FormallyEtale A B :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl : A ≃ₐ[A] B)
  (KaehlerDifferential.isBaseChange_of_formallyEtale R A B).basis b

private lemma kaehlerBasisOfAlgEquiv_apply_D {R A B ι : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (b : Module.Basis ι A Ω[A⁄R])
    {i : ι} {a : A} (hb : b i = D R A a) :
    kaehlerBasisOfAlgEquiv e b i = D R B (e a) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := .of_algebraMap_eq fun r => (e.commutes r).symm
  have _ : Algebra.FormallyEtale A B :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl : A ≃ₐ[A] B)
  change (KaehlerDifferential.isBaseChange_of_formallyEtale R A B).basis b i = D R B (e a)
  rw [IsBaseChange.basis_apply, hb]
  exact KaehlerDifferential.map_D R R A B a

private lemma kaehlerBasis_quotientEquivAlgOfEq_reindex_D
    {k Q : Type*} [CommRing k] [CommRing Q] [Algebra k Q]
    {I J : Ideal Q} (hIJ : I = J) {n m : ℕ} (hnm : n = m)
    (b₀ : Module.Basis (Fin n) (Q ⧸ I) Ω[(Q ⧸ I)⁄k])
    (y₀ : Fin n → Q)
    (hb₀ : ∀ i, b₀ i = D k (Q ⧸ I) (Ideal.Quotient.mk I (y₀ i)))
    (j : Fin m) :
    ((kaehlerBasisOfAlgEquiv (Ideal.quotientEquivAlgOfEq k hIJ) b₀).reindex (finCongr hnm)) j =
      D k (Q ⧸ J) (Ideal.Quotient.mk J (y₀ (Fin.cast hnm.symm j))) := by
  have hj : (finCongr hnm).symm j = Fin.cast hnm.symm j := rfl
  rw [Module.Basis.reindex_apply, hj,
    kaehlerBasisOfAlgEquiv_apply_D _ b₀ (hb₀ (Fin.cast hnm.symm j)),
    Ideal.quotientEquivAlgOfEq_mk]

/-- Elements `g : Fin c → Q` in the maximal ideal of a regular local ring `Q` that are linearly
independent modulo `𝔪_Q²` form a regular sequence in `Q`. -/
theorem isRegular_of_linearIndependent_mod_sq :
    ∀ {c : ℕ} {Q : Type*} [CommRing Q] [IsRegularLocalRing Q] {g : Fin c → Q},
      (∀ i, g i ∈ maximalIdeal Q) →
      (∀ a : Fin c → Q, ∑ i, a i * g i ∈ maximalIdeal Q ^ 2 → ∀ i, a i ∈ maximalIdeal Q) →
      RingTheory.Sequence.IsRegular Q (List.ofFn g)
  | 0, Q, _, _, g, _, _ => by
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil Q Q
  | c + 1, Q, _, _, g, hgm, hli => by
    rw [List.ofFn_succ]
    have hg0_sq : g 0 ∉ maximalIdeal Q ^ 2 := by
      intro hmem
      have h1 : (Pi.single (M := fun _ : Fin (c + 1) => Q) (0 : Fin (c + 1)) (1 : Q)) 0 ∈
          maximalIdeal Q := by
        refine hli (Pi.single (M := fun _ : Fin (c + 1) => Q) 0 1) ?_ 0
        simpa [Pi.single_apply] using hmem
      rw [Pi.single_eq_same] at h1
      exact (maximalIdeal.isMaximal Q).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hg0_ne : g 0 ≠ 0 := fun h => hg0_sq (h ▸ zero_mem _)
    have hreg0 : IsSMulRegular Q (g 0) := by
      intro a b hab
      exact mul_left_cancel₀ hg0_ne hab
    let _ : IsRegularLocalRing (Q ⧸ Ideal.span {g 0}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton (hgm 0) hg0_sq
    let q := Ideal.Quotient.mk (Ideal.span {g 0})
    have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hq_loc : IsLocalHom q := IsLocalHom.of_surjective q hq_surj
    have hgm' : ∀ i : Fin c, q (g i.succ) ∈ maximalIdeal (Q ⧸ Ideal.span {g 0}) := fun i => by
      rw [← map_maximalIdeal_of_surjective q hq_surj]
      exact Ideal.mem_map_of_mem q (hgm i.succ)
    have hli' : ∀ a' : Fin c → (Q ⧸ Ideal.span {g 0}),
        ∑ i, a' i * q (g i.succ) ∈ maximalIdeal (Q ⧸ Ideal.span {g 0}) ^ 2 →
        ∀ i, a' i ∈ maximalIdeal (Q ⧸ Ideal.span {g 0}) := by
      intro a' ha' i
      choose a ha using fun j => hq_surj (a' j)
      have hsum_q : q (∑ j, a j * g j.succ) ∈ maximalIdeal (Q ⧸ Ideal.span {g 0}) ^ 2 := by
        simpa [map_sum, map_mul, ha] using ha'
      rw [TauCeti.IsLocalRing.apply_mem_maximalIdeal_sq_iff hq_surj, Ideal.mk_ker] at hsum_q
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hsum_q
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hu
      let a₀ : Fin (c + 1) → Q := Fin.cons (-b) a
      have ha₀_sum : ∑ j : Fin (c + 1), a₀ j * g j ∈ maximalIdeal Q ^ 2 := by
        rw [Fin.sum_univ_succ]
        have hEq : a₀ 0 * g 0 + ∑ j : Fin c, a₀ j.succ * g j.succ = v := by
          simp only [a₀, Fin.cons_zero, Fin.cons_succ]
          linear_combination -huv
        rw [hEq]
        exact hv
      have hai : a i ∈ maximalIdeal Q := by
        simpa [a₀] using hli a₀ ha₀_sum i.succ
      rw [← ha i, ← map_maximalIdeal_of_surjective q hq_surj]
      exact Ideal.mem_map_of_mem q hai
    have hih := isRegular_of_linearIndependent_mod_sq (Q := Q ⧸ Ideal.span {g 0}) hgm' hli'
    refine RingTheory.Sequence.IsRegular.cons' hreg0 ?_
    have hmap : (List.ofFn (fun i : Fin c => g i.succ)).map q = List.ofFn (fun i => q (g i.succ)) :=
      by rw [List.map_ofFn]; rfl
    rw [hmap]
    exact (quotSMulTopEquivQuotSpan (g 0)).symm.isRegular_congr _ |>.1 hih

/-! ### Section 2: Formal-smoothness kernel comparison -/

/-- **Kernel comparison between two formally smooth presentations.**
Let `W` be a local Noetherian formally smooth `k`-algebra surjecting onto `A` with kernel
`J ≤ 𝔪_W²`, and let `W₁` be another formally smooth `k`-algebra surjecting onto `A` with kernel
`Ideal.span S`. Then `J` is generated by a family indexed by `S`. -/
theorem ideal_eq_span_of_formallySmooth_quotient
    {k W W₁ A : Type*} [CommRing k] [CommRing W] [IsLocalRing W] [IsNoetherianRing W]
    [CommRing W₁] [CommRing A] [Algebra k W] [Algebra k W₁] [Algebra k A]
    [Algebra.FormallySmooth k W] [Algebra.FormallySmooth k W₁]
    (π : W →ₐ[k] A) (hπ : Function.Surjective π)
    (hJsq : RingHom.ker (π : W →+* A) ≤ maximalIdeal W ^ 2)
    (π₁ : W₁ →ₐ[k] A) (hπ₁ : Function.Surjective π₁)
    {S : Set W₁} (hS : RingHom.ker (π₁ : W₁ →+* A) = Ideal.span S) :
    ∃ t : S → W, RingHom.ker (π : W →+* A) = Ideal.span (Set.range t) := by
  classical
  set J : Ideal W := RingHom.ker (π : W →+* A)
  set I₁ : Ideal W₁ := RingHom.ker (π₁ : W₁ →+* A)
  let mkW : W →ₐ[k] W ⧸ J ^ 2 := Ideal.Quotient.mkₐ k (J ^ 2)
  let mkW₁ : W₁ →ₐ[k] W₁ ⧸ I₁ ^ 2 := Ideal.Quotient.mkₐ k (I₁ ^ 2)
  let qW : (W ⧸ J ^ 2) →ₐ[k] A := Ideal.Quotient.liftₐ (J ^ 2) π fun w hw =>
    Ideal.pow_le_self (by norm_num : 2 ≠ 0) hw
  let qW₁ : (W₁ ⧸ I₁ ^ 2) →ₐ[k] A := Ideal.Quotient.liftₐ (I₁ ^ 2) π₁ fun w hw =>
    Ideal.pow_le_self (by norm_num : 2 ≠ 0) hw
  have hqW_surj : Function.Surjective qW := fun a => by
    obtain ⟨w, rfl⟩ := hπ a
    exact ⟨mkW w, rfl⟩
  have hqW₁_surj : Function.Surjective qW₁ := fun a => by
    obtain ⟨w, rfl⟩ := hπ₁ a
    exact ⟨mkW₁ w, rfl⟩
  have hqW_ker : RingHom.ker (qW : (W ⧸ J ^ 2) →+* A) = J.map (Ideal.Quotient.mk (J ^ 2)) := by
    ext x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    change π w = 0 ↔ Ideal.Quotient.mk (J ^ 2) w ∈ J.map (Ideal.Quotient.mk (J ^ 2))
    rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 (Ideal.pow_le_self (by norm_num : 2 ≠ 0))]
    rfl
  have hqW₁_ker : RingHom.ker (qW₁ : (W₁ ⧸ I₁ ^ 2) →+* A) =
      I₁.map (Ideal.Quotient.mk (I₁ ^ 2)) := by
    ext x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    change π₁ w = 0 ↔ Ideal.Quotient.mk (I₁ ^ 2) w ∈ I₁.map (Ideal.Quotient.mk (I₁ ^ 2))
    rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 (Ideal.pow_le_self (by norm_num : 2 ≠ 0))]
    rfl
  have hqW_nil : IsNilpotent (RingHom.ker (qW : (W ⧸ J ^ 2) →+* A)) := by
    refine ⟨2, ?_⟩
    rw [hqW_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  have hqW₁_nil : IsNilpotent (RingHom.ker (qW₁ : (W₁ ⧸ I₁ ^ 2) →+* A)) := by
    refine ⟨2, ?_⟩
    rw [hqW₁_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  -- Lift `π₁` along `qW` to `ψ : W₁ →ₐ[k] W ⧸ J²`, and `π` along `qW₁` to `φ : W →ₐ[k] W₁ ⧸ I₁²`.
  let ψ : W₁ →ₐ[k] W ⧸ J ^ 2 := Algebra.FormallySmooth.liftOfSurjective π₁ qW hqW_surj hqW_nil
  let φ : W →ₐ[k] W₁ ⧸ I₁ ^ 2 := Algebra.FormallySmooth.liftOfSurjective π qW₁ hqW₁_surj hqW₁_nil
  have hψ_ker : ∀ x ∈ I₁, ψ x ∈ RingHom.ker (qW : (W ⧸ J ^ 2) →+* A) := fun x hx =>
    (Algebra.FormallySmooth.liftOfSurjective_apply π₁ qW hqW_surj hqW_nil x).trans hx
  have hker_sq_bot : (J.map (Ideal.Quotient.mk (J ^ 2))) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self (J ^ 2)
  have hψ_sq : ∀ x ∈ I₁ ^ 2, ψ x = 0 := by
    intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => by
      rw [map_add, ha, hb, add_zero])
    rw [map_mul]
    have hmul : ψ a * ψ b ∈ (J.map (Ideal.Quotient.mk (J ^ 2))) *
        (J.map (Ideal.Quotient.mk (J ^ 2))) :=
      Ideal.mul_mem_mul (hqW_ker ▸ hψ_ker a ha) (hqW_ker ▸ hψ_ker b hb)
    rw [← pow_two, hker_sq_bot] at hmul
    exact hmul
  let ψbar : (W₁ ⧸ I₁ ^ 2) →ₐ[k] W ⧸ J ^ 2 := Ideal.Quotient.liftₐ (I₁ ^ 2) ψ hψ_sq
  let α : W →ₐ[k] W ⧸ J ^ 2 := ψbar.comp φ
  have hα_compat : ∀ w : W, qW (α w) = π w := fun w => by
    have hq_comp : qW.comp ψbar = qW₁ := by
      apply Ideal.Quotient.algHom_ext
      ext x
      exact Algebra.FormallySmooth.liftOfSurjective_apply π₁ qW hqW_surj hqW_nil x
    calc qW (α w) = (qW.comp ψbar) (φ w) := rfl
      _ = qW₁ (φ w) := congrArg (fun f => f (φ w)) hq_comp
      _ = π w := Algebra.FormallySmooth.liftOfSurjective_apply π qW₁ hqW₁_surj hqW₁_nil w
  -- Choose lifts `t s ∈ J` of `ψ s` for each `s ∈ S`.
  have ht_ex : ∀ s : S, ∃ w ∈ J, mkW w = ψ s.1 := fun s => by
    have hs : ψ s.1 ∈ J.map (Ideal.Quotient.mk (J ^ 2)) :=
      hqW_ker ▸ hψ_ker s.1 (hS.symm ▸ Ideal.subset_span s.2)
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (ψ s.1)
    rw [← hw, Ideal.mem_quotient_iff_mem_sup,
      sup_eq_left.2 (Ideal.pow_le_self (by norm_num : 2 ≠ 0))] at hs
    exact ⟨w, hs, hw⟩
  choose t htJ htmk using ht_ex
  set T : Ideal W := Ideal.span (Set.range t)
  have hTJ : T ≤ J := Ideal.span_le.2 (Set.range_subset_iff.2 htJ)
  -- For every `h ∈ J`, `α h ∈ T.map mkW`.
  have hα_mem : ∀ h ∈ J, α h ∈ T.map (Ideal.Quotient.mk (J ^ 2)) := by
    intro h hh
    have hφh : φ h ∈ RingHom.ker (qW₁ : (W₁ ⧸ I₁ ^ 2) →+* A) :=
      (Algebra.FormallySmooth.liftOfSurjective_apply π qW₁ hqW₁_surj hqW₁_nil h).trans hh
    rw [hqW₁_ker] at hφh
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (φ h)
    rw [← hx, Ideal.mem_quotient_iff_mem_sup,
      sup_eq_left.2 (Ideal.pow_le_self (by norm_num : 2 ≠ 0))] at hφh
    have hαx : α h = ψ x := by
      change ψbar (φ h) = ψ x
      rw [← hx]
      rfl
    rw [hαx]
    rw [hS] at hφh
    clear hx hαx
    induction hφh using Submodule.span_induction with
    | mem s hs =>
      rw [← htmk ⟨s, hs⟩]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨s, hs⟩, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ ha
  -- The difference `D w := α w - mkW w` satisfies the Leibniz rule modulo `(ker qW)² = ⊥`.
  let D : W → W ⧸ J ^ 2 := fun w => α w - mkW w
  have hD_ker : ∀ w : W, D w ∈ J.map (Ideal.Quotient.mk (J ^ 2)) := fun w => by
    rw [← hqW_ker]
    change qW (α w - mkW w) = 0
    rw [map_sub, hα_compat]
    exact sub_self (π w)
  have hD_mul : ∀ u v : W, D (u * v) = mkW u * D v + mkW v * D u := fun u v => by
    have hprod : D u * D v = 0 := by
      have hmem : D u * D v ∈ (J.map (Ideal.Quotient.mk (J ^ 2))) *
          (J.map (Ideal.Quotient.mk (J ^ 2))) :=
        Ideal.mul_mem_mul (hD_ker u) (hD_ker v)
      rw [← pow_two, hker_sq_bot] at hmem
      exact hmem
    change α (u * v) - mkW (u * v) = mkW u * (α v - mkW v) + mkW v * (α u - mkW u)
    rw [map_mul, map_mul]
    have hcalc : (α u - mkW u) * (α v - mkW v) = 0 := hprod
    linear_combination hcalc
  have hD_sq : ∀ w ∈ maximalIdeal W ^ 2,
      D w ∈ (maximalIdeal W * J).map (Ideal.Quotient.mk (J ^ 2)) := by
    intro w hw
    rw [pow_two] at hw
    refine Submodule.mul_induction_on hw (fun u hu v hv => ?_) (fun a b ha hb => ?_)
    · rw [hD_mul, Ideal.map_mul]
      refine add_mem (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hu) (hD_ker v))
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hv) (hD_ker u))
    · have hadd : D (a + b) = D a + D b := by
        change α (a + b) - mkW (a + b) = (α a - mkW a) + (α b - mkW b)
        rw [map_add, map_add]; ring
      rw [hadd]
      exact add_mem ha hb
  -- Conclude `J ≤ T ⊔ 𝔪_W * J` and apply Nakayama's lemma.
  have hJ_le : J ≤ T ⊔ maximalIdeal W • J := by
    intro h hh
    have hmk : Ideal.Quotient.mk (J ^ 2) h ∈
        (T ⊔ maximalIdeal W * J).map (Ideal.Quotient.mk (J ^ 2)) := by
      have heq : Ideal.Quotient.mk (J ^ 2) h = α h - D h := by
        change mkW h = α h - (α h - mkW h); ring
      rw [heq, Ideal.map_sup]
      exact sub_mem (Ideal.mem_sup_left (hα_mem h hh))
        (Ideal.mem_sup_right (hD_sq h (hJsq hh)))
    rw [Ideal.mem_quotient_iff_mem_sup] at hmk
    have hJ2_le : J ^ 2 ≤ maximalIdeal W * J := by
      rw [pow_two]
      exact Ideal.mul_mono_left (hJsq.trans (Ideal.pow_le_self (by norm_num : 2 ≠ 0)))
    have hsup : (T ⊔ maximalIdeal W * J) ⊔ J ^ 2 = T ⊔ maximalIdeal W * J :=
      sup_eq_left.2 (hJ2_le.trans le_sup_right)
    rw [hsup, ← smul_eq_mul] at hmk
    exact hmk
  refine ⟨t, le_antisymm ?_ hTJ⟩
  exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian J)
    (IsLocalRing.ringJacobson_eq_maximalIdeal W).ge hJ_le

/-- Smooth special case of `ideal_eq_span_of_formallySmooth_quotient`: if `A` itself is formally
smooth over `k` and `ker π ≤ 𝔪_W²`, then `ker π = ⊥`. -/
theorem ideal_eq_bot_of_formallySmooth_quotient
    {k W A : Type*} [CommRing k] [CommRing W] [IsLocalRing W] [IsNoetherianRing W]
    [CommRing A] [Algebra k W] [Algebra k A]
    [Algebra.FormallySmooth k W] [Algebra.FormallySmooth k A]
    (π : W →ₐ[k] A) (hπ : Function.Surjective π)
    (hJsq : RingHom.ker (π : W →+* A) ≤ maximalIdeal W ^ 2) :
    RingHom.ker (π : W →+* A) = ⊥ := by
  obtain ⟨t, ht⟩ := ideal_eq_span_of_formallySmooth_quotient π hπ hJsq (AlgHom.id k A)
    Function.surjective_id (S := ∅) (by
      ext x
      simp)
  rw [ht]
  have hrange : Set.range t = ∅ := Set.range_eq_empty _
  rw [hrange, Ideal.span_empty]

/-- Hypersurface special case of `ideal_eq_span_of_formallySmooth_quotient`: if `A` has a
formally smooth presentation with principal kernel, then `ker π` is also principal. -/
theorem ideal_eq_span_singleton_of_formallySmooth_quotient
    {k W W₁ A : Type*} [CommRing k] [CommRing W] [IsLocalRing W] [IsNoetherianRing W]
    [CommRing W₁] [CommRing A] [Algebra k W] [Algebra k W₁] [Algebra k A]
    [Algebra.FormallySmooth k W] [Algebra.FormallySmooth k W₁]
    (π : W →ₐ[k] A) (hπ : Function.Surjective π)
    (hJsq : RingHom.ker (π : W →+* A) ≤ maximalIdeal W ^ 2)
    (π₁ : W₁ →ₐ[k] A) (hπ₁ : Function.Surjective π₁)
    {f₁ : W₁} (hf₁ : RingHom.ker (π₁ : W₁ →+* A) = Ideal.span {f₁}) :
    ∃ f : W, RingHom.ker (π : W →+* A) = Ideal.span {f} := by
  obtain ⟨t, ht⟩ := ideal_eq_span_of_formallySmooth_quotient π hπ hJsq π₁ hπ₁ hf₁
  refine ⟨t ⟨f₁, Set.mem_singleton f₁⟩, ?_⟩
  rw [ht]
  congr 1
  ext w
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    have hx' : x = f₁ := Set.mem_singleton_iff.1 hx
    subst hx'
    exact Set.mem_singleton _
  · intro hw
    rw [Set.mem_singleton_iff.1 hw]
    exact ⟨⟨f₁, Set.mem_singleton f₁⟩, rfl⟩

/-! ### Section 3: Local LCI presentations at smooth points and nodes in `𝔸ʳ` -/

/-- Explicit local coordinates at a maximal ideal `m` of `MvPolynomial (Fin r) k` over an
algebraically closed field `k`: centered coordinates `xᵢ = Xᵢ - cᵢ`, basis `dxᵢ` of `Ω[Q⁄k]`,
and formal étaleness of the residue field. -/
theorem mvPolynomial_maximal_coordinates
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ}
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] :
    ∃ (c : Fin r → k)
      (b : Module.Basis (Fin r) (Localization.AtPrime m) Ω[(Localization.AtPrime m)⁄k]),
      m = Ideal.span (Set.range fun i : Fin r =>
        MvPolynomial.X i - MvPolynomial.C (c i)) ∧
      maximalIdeal (Localization.AtPrime m) =
        Ideal.span (Set.range fun i : Fin r =>
          algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)
            (MvPolynomial.X i - MvPolynomial.C (c i))) ∧
      (∀ i : Fin r, b i = D k (Localization.AtPrime m)
        (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)
          (MvPolynomial.X i - MvPolynomial.C (c i)))) ∧
      Algebra.FormallyEtale k (ResidueField (Localization.AtPrime m)) := by
  classical
  let P₀ := MvPolynomial (Fin r) k
  let Q := Localization.AtPrime m
  obtain ⟨c, hc⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (k := k) k ‹m.IsMaximal›
  have hm_eq : m = Ideal.span (Set.range fun i : Fin r =>
      MvPolynomial.X i - MvPolynomial.C (c i)) := by
    have hker : RingHom.ker (MvPolynomial.aeval c : P₀ →ₐ[k] k).toRingHom = m := by
      ext p
      rw [hc, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      rfl
    have hle :
        Ideal.span (Set.range fun i : Fin r => MvPolynomial.X i - MvPolynomial.C (c i)) ≤ m :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
        rw [← hker]
        change (MvPolynomial.aeval c : P₀ →ₐ[k] k) (MvPolynomial.X i - MvPolynomial.C (c i)) = 0
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_self])
    refine le_antisymm ?_ hle
    intro p hp
    -- Taylor shift `p(X) = q(X - c)` using the automorphism `Xᵢ ↦ Xᵢ + cᵢ`.
    let σ : P₀ →ₐ[k] P₀ := MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i))
    let τ : P₀ →ₐ[k] P₀ := MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (c i))
    have hτσ : τ (σ p) = p := by
      have hcomp : τ.comp σ = AlgHom.id k P₀ := MvPolynomial.algHom_ext fun i => by
        have hσX : σ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (c i) :=
          MvPolynomial.aeval_X _ i
        have hτX : τ (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (c i) :=
          MvPolynomial.aeval_X _ i
        have hτC : τ (MvPolynomial.C (c i)) = MvPolynomial.C (c i) := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        change τ (σ (MvPolynomial.X i)) = MvPolynomial.X i
        rw [hσX, map_add, hτX, hτC, sub_add_cancel]
      exact congrArg (fun f => f p) hcomp
    set q := σ p
    have hq0 : MvPolynomial.constantCoeff q = 0 := by
      have heval : MvPolynomial.aeval (0 : Fin r → k) q = MvPolynomial.aeval c p := by
        have hcomp : (MvPolynomial.aeval (0 : Fin r → k)).comp σ = MvPolynomial.aeval c :=
          MvPolynomial.algHom_ext fun i => by simp [σ]
        exact congrArg (fun f => f p) hcomp
      have hp0 : MvPolynomial.aeval c p = 0 := by
        have hp' : p ∈ RingHom.ker (MvPolynomial.aeval c : P₀ →ₐ[k] k).toRingHom := hker.symm ▸ hp
        exact hp'
      have h0eq : (MvPolynomial.aeval (0 : Fin r → k) : P₀ →ₐ[k] k).toRingHom =
          MvPolynomial.constantCoeff :=
        MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by simp)
      have hc0 : MvPolynomial.constantCoeff q = MvPolynomial.aeval (0 : Fin r → k) q :=
        (congrArg (fun f => f q) h0eq).symm
      rw [hc0, heval, hp0]
    have hq_span : q ∈ Ideal.span (Set.range (MvPolynomial.X : Fin r → P₀)) := by
      rw [MvPolynomial.as_sum q]
      refine Ideal.sum_mem _ fun d _ => ?_
      by_cases hd0 : d = 0
      · subst hd0
        have hc0 : q.coeff 0 = 0 := by
          simpa [MvPolynomial.constantCoeff_eq] using hq0
        rw [hc0, map_zero]
        exact zero_mem _
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd0
        rw [Finsupp.zero_apply] at hi
        have hd_eq : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [Ne.symm hji]
        have hdecomp : MvPolynomial.monomial d (q.coeff d) =
            MvPolynomial.monomial (d - Finsupp.single i 1) (q.coeff d) *
              MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hd_eq]
        rw [hdecomp]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hp_mem : τ q ∈ Ideal.span (Set.range fun i : Fin r =>
        MvPolynomial.X i - MvPolynomial.C (c i)) := by
      have hmap := Ideal.mem_map_of_mem (τ : P₀ →+* P₀) hq_span
      rw [Ideal.map_span, ← Set.range_comp] at hmap
      have hfun : (fun x : Fin r => (τ : P₀ →+* P₀) (MvPolynomial.X x)) =
          (fun i : Fin r => MvPolynomial.X i - MvPolynomial.C (c i)) :=
        funext fun i => MvPolynomial.aeval_X _ i
      rwa [Function.comp_def, hfun] at hmap
    rwa [hτσ] at hp_mem
  have hmQ : maximalIdeal Q = Ideal.span (Set.range fun i : Fin r =>
      algebraMap P₀ Q (MvPolynomial.X i - MvPolynomial.C (c i))) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := m)]
    change Ideal.map (algebraMap P₀ Q) m = _
    conv_lhs => arg 2; rw [hm_eq]
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  let b : Module.Basis (Fin r) Q Ω[Q⁄k] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale k P₀ Q).basis
      (KaehlerDifferential.mvPolynomialBasis k (Fin r))
  have hb : ∀ i : Fin r,
      b i = D k Q (algebraMap P₀ Q (MvPolynomial.X i - MvPolynomial.C (c i))) := by
    intro i
    rw [map_sub, map_sub, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k P₀ Q,
      Derivation.map_algebraMap, sub_zero]
    simp only [b, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply]
    exact KaehlerDifferential.map_D k k P₀ Q (MvPolynomial.X i)
  -- The residue field `ResidueField Q` is isomorphic to `k`, hence formally étale over `k`.
  have hκ_et : Algebra.FormallyEtale k (ResidueField Q) := by
    let f : Q →ₐ[k] k :=
      { toRingHom := IsLocalization.lift (M := m.primeCompl)
          (g := (MvPolynomial.aeval c : P₀ →ₐ[k] k).toRingHom)
          (fun y => by
            let y0 : P₀ := y
            have hy : y0 ∉ m := y.2
            have hne : (MvPolynomial.aeval c : P₀ →ₐ[k] k).toRingHom y0 ≠ 0 := by
              intro h0
              have hmem : y0 ∈ m := by
                rw [hc, MvPolynomial.mem_vanishingIdeal_singleton_iff]
                exact h0
              exact hy hmem
            exact isUnit_iff_ne_zero.2 hne)
        commutes' := fun a => by
          change IsLocalization.lift _ (algebraMap k Q a) = a
          rw [IsScalarTower.algebraMap_apply k P₀ Q, IsLocalization.lift_eq]
          change MvPolynomial.aeval c (algebraMap k P₀ a) = a
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, Algebra.algebraMap_self,
            RingHom.id_apply] }
    have hf_surj : Function.Surjective f := fun a => ⟨algebraMap k Q a, by simp⟩
    have hf_ker : RingHom.ker (f : Q →+* k) = maximalIdeal Q :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hf_surj)
    let eκ : ResidueField Q ≃ₐ[k] k :=
      (Ideal.quotientEquivAlgOfEq k hf_ker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hf_surj)
    exact Algebra.FormallyEtale.of_equiv eκ.symm
  exact ⟨c, b, hm_eq, hmQ, hb, hκ_et⟩

/-- Helper: given a surjective algebra map `P₀ →ₐ[k] B` with kernel `I₀` and a maximal ideal `m`
of `P₀` with `I₀ ≤ m`, construct the localized quotient surjection `Q →ₐ[k] A` with kernel
`I₀.map (algebraMap P₀ Q)`, where `Q = Localization.AtPrime m` and `A = Localization.AtPrime m̄`. -/
private theorem localization_quotient_surjection
    {k P₀ : Type*} [CommRing k] [CommRing P₀] [Algebra k P₀]
    (I₀ : Ideal P₀) (m : Ideal P₀) [m.IsPrime] (hIm : I₀ ≤ m) :
    let mB : Ideal (P₀ ⧸ I₀) := m.map (Ideal.Quotient.mk I₀)
    have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    ∃ π : Localization.AtPrime m →ₐ[k] Localization.AtPrime mB,
      Function.Surjective π ∧
      (∀ p : P₀, π (algebraMap P₀ (Localization.AtPrime m) p) =
        algebraMap (P₀ ⧸ I₀) (Localization.AtPrime mB) (Ideal.Quotient.mk I₀ p)) ∧
      RingHom.ker (π : Localization.AtPrime m →+* Localization.AtPrime mB) =
        I₀.map (algebraMap P₀ (Localization.AtPrime m)) := by
  intro mB hprim
  let B := P₀ ⧸ I₀
  let Q := Localization.AtPrime m
  let A := Localization.AtPrime mB
  have hcomap : mB.comap (Ideal.Quotient.mk I₀) = m := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hIm]
  have hT : m.primeCompl.map (Ideal.Quotient.mk I₀) = mB.primeCompl := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨q, hqm, hqp⟩ hmem
      have hq_mem : q ∈ mB.comap (Ideal.Quotient.mk I₀) := by
        change Ideal.Quotient.mk I₀ q ∈ mB
        rwa [hqp]
      exact hqm (hcomap ▸ hq_mem)
    · intro hp
      refine ⟨p, ?_, rfl⟩
      intro hpm
      exact hp (Ideal.mem_map_of_mem _ hpm)
  have _ : IsLocalization (m.primeCompl.map (Ideal.Quotient.mk I₀)) A := by
    rw [hT]; infer_instance
  let π₀ : Q →+* A :=
    IsLocalization.map A (Ideal.Quotient.mk I₀) (hT.symm ▸ m.primeCompl.le_comap_map)
  have hπ₀ : ∀ p : P₀, π₀ (algebraMap P₀ Q p) = algebraMap B A (Ideal.Quotient.mk I₀ p) :=
    fun p => IsLocalization.map_eq _ p
  let π : Q →ₐ[k] A :=
    { π₀ with
      commutes' := fun a => by
        change π₀ (algebraMap k Q a) = algebraMap k A a
        rw [IsScalarTower.algebraMap_apply k P₀ Q, hπ₀, ← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k P₀ B, ← IsScalarTower.algebraMap_apply k B A] }
  have hπ_surj : Function.Surjective π :=
    IsLocalization.map_surjective_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : Q →+* A) = I₀.map (algebraMap P₀ Q) := by
    have hk := IsLocalization.ker_map (S := Q) A (Ideal.Quotient.mk I₀) hT
    rw [Ideal.mk_ker] at hk
    exact hk
  exact ⟨π, hπ_surj, hπ₀, hker⟩

/-- Helper: at a smooth prime `mB` of an essentially finite-type `k`-algebra `B` that is locally
`IsStandardSyntomicOfRelativeDimension 1` over `k`, if `fittingIdeal A Ω[A⁄k] 1 = ⊤` (for
`A = Localization.AtPrime mB`) and `ResidueField A` is formally étale over `k`, then `A` is
formally smooth over `k` and its cotangent space has dimension `1`. -/
private theorem formallySmooth_and_finrank_cotangentSpace_eq_one
    {k B : Type*} [Field k] [CommRing B] [Algebra k B] [Algebra.EssFiniteType k B]
    (mB : Ideal B) [mB.IsPrime]
    (a : B) (ha : a ∉ mB)
    [hSyn : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a)]
    [Algebra.FormallyEtale k (ResidueField (Localization.AtPrime mB))]
    (hfit : fittingIdeal (Localization.AtPrime mB) Ω[(Localization.AtPrime mB)⁄k] 1 = ⊤) :
    Algebra.FormallySmooth k (Localization.AtPrime mB) ∧
      finrank (ResidueField (Localization.AtPrime mB))
        (CotangentSpace (Localization.AtPrime mB)) = 1 := by
  classical
  let A := Localization.AtPrime mB
  let B' := Localization.Away a
  have hdisj : Disjoint (Submonoid.powers a : Set B) mB := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let mB' : Ideal B' := mB.map (algebraMap B B')
  have _ : mB'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B' mB inferInstance hdisj
  have hunder : mB'.under B = mB :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisj
  have hprimeCompl : (mB'.under B).primeCompl = mB.primeCompl := by
    ext x; simp [Ideal.mem_primeCompl_iff, hunder]
  have _ : IsLocalization mB.primeCompl (Localization.AtPrime (mB'.under B)) := by
    rw [← hprimeCompl]; infer_instance
  let eA : Localization.AtPrime mB' ≃ₐ[k] A :=
    ((IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (Submonoid.powers a) mB').symm.trans
      (IsLocalization.algEquiv mB.primeCompl
        (Localization.AtPrime (mB'.under B)) A)).restrictScalars k
  have hfpB' : Algebra.FinitePresentation k B' := hSyn.finitePresentation
  have hnotle : ¬ fittingIdeal B' Ω[B'⁄k] 1 ≤ mB' := by
    intro hle
    have hmap : (fittingIdeal B' Ω[B'⁄k] 1).map (algebraMap B' (Localization.AtPrime mB')) ≤
        maximalIdeal (Localization.AtPrime mB') :=
      (Ideal.map_mono hle).trans (Localization.AtPrime.map_eq_maximalIdeal (I := mB')).le
    rw [← (KaehlerDifferential.isBaseChange_of_formallyEtale k B'
        (Localization.AtPrime mB')).fittingIdeal_eq_map 1] at hmap
    have htop : fittingIdeal (Localization.AtPrime mB') Ω[(Localization.AtPrime mB')⁄k] 1 = ⊤ := by
      have h1 := fittingIdeal_kaehlerDifferential_eq_map_algEquiv eA.symm 1
      rw [hfit, Ideal.map_top] at h1
      exact h1
    rw [htop] at hmap
    exact (maximalIdeal.isMaximal (Localization.AtPrime mB')).ne_top (top_le_iff.1 hmap)
  have hsmB' : Algebra.IsSmoothAt k mB' := by
    by_contra hnsm
    exact hnotle ((Ideal.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt
      (R := k) (S := B') (n := 1) mB').2 hnsm)
  have hsmA : Algebra.FormallySmooth k A := Algebra.FormallySmooth.of_equiv eA
  -- Determine `finrank (ResidueField A) (CotangentSpace A) = 1` via a standard smooth chart `T`.
  obtain ⟨g, hg, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k mB'
  let T := Localization.Away g
  have _ : Algebra.IsStandardSmooth k T := hstd
  have _ : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k T :=
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away g
  have hdisjT : Disjoint (Submonoid.powers g : Set B') mB' := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let qT : Ideal T := mB'.map (algebraMap B' T)
  have _ : qT.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ T mB' inferInstance hdisjT
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := k) (S := T)
  have _ : Algebra.IsStandardSmoothOfRelativeDimension P.dimension k T :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hdim : P.dimension = 1 := by
    have _ : Nontrivial (qT.ResidueField ⊗[k] T) :=
      (Algebra.TensorProduct.lift (AlgHom.id k qT.ResidueField)
        (IsScalarTower.toAlgHom k T qT.ResidueField)
        (fun _ _ => Commute.all _ _)).toRingHom.domain_nontrivial
    have h₁ := ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension qT.ResidueField
      (S := qT.ResidueField ⊗[k] T) P.dimension
    have h₂ :=
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_tensorProduct_of_field
        (n := 1) (R := k) (S := T) qT.ResidueField
    exact_mod_cast h₁.symm.trans h₂
  have _ : Nontrivial T := (algebraMap T qT.ResidueField).domain_nontrivial
  have hrankT : finrank T Ω[T⁄k] = 1 := by
    rw [← hdim]
    exact finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential P.dimension)
  let bT : Module.Basis (Fin 1) T Ω[T⁄k] := Module.finBasisOfFinrankEq T Ω[T⁄k] hrankT
  have hunderT : qT.under B' = mB' :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisjT
  have hprimeComplT : (qT.under B').primeCompl = mB'.primeCompl := by
    ext x; simp [Ideal.mem_primeCompl_iff, hunderT]
  have _ : IsLocalization mB'.primeCompl (Localization.AtPrime (qT.under B')) := by
    rw [← hprimeComplT]; infer_instance
  let eTA : Localization.AtPrime qT ≃ₐ[k] A :=
    (((IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (Submonoid.powers g) qT).symm.trans
      (IsLocalization.algEquiv mB'.primeCompl (Localization.AtPrime (qT.under B'))
        (Localization.AtPrime mB'))).restrictScalars k).trans eA
  let bqT : Module.Basis (Fin 1) (Localization.AtPrime qT) Ω[(Localization.AtPrime qT)⁄k] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale k T (Localization.AtPrime qT)).basis bT
  let bA : Module.Basis (Fin 1) A Ω[A⁄k] := kaehlerBasisOfAlgEquiv eTA bqT
  let bκ : Module.Basis (Fin 1) (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) :=
    Algebra.TensorProduct.basis (ResidueField A) bA
  have hfin_Ω : finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) = 1 := by
    rw [Module.finrank_eq_card_basis bκ, Fintype.card_fin]
  have hbij := KaehlerDifferential.kerCotangentToTensor_bijective_of_formallyEtale
    (R := k) (P := A) (S := ResidueField A) residue_surjective
  have hker : RingHom.ker (algebraMap A (ResidueField A)) = maximalIdeal A := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  let eKerA : CotangentSpace A ≃ₗ[A] (RingHom.ker (algebraMap A (ResidueField A))).Cotangent :=
    Eq.rec (motive := fun J _ => CotangentSpace A ≃ₗ[A] J.Cotangent)
      (LinearEquiv.refl A (CotangentSpace A)) hker.symm
  let eCot : CotangentSpace A ≃ₗ[ResidueField A] (ResidueField A ⊗[A] Ω[A⁄k]) :=
    (eKerA.trans (LinearEquiv.ofBijective _ hbij)).extendScalarsOfSurjective residue_surjective
  have hfin_cot : finrank (ResidueField A) (CotangentSpace A) = 1 :=
    eCot.finrank_eq.trans hfin_Ω
  exact ⟨hsmA, hfin_cot⟩

/-- **Local LCI presentation at a smooth point of a curve in `𝔸ʳ`.**
Given `I₀ ≤ m` maximal in `P₀ = MvPolynomial (Fin r) k` (`[Field k] [IsAlgClosed k]`, `1 ≤ r`)
with `B = P₀ ⧸ I₀`, locally standard syntomic of relative dimension `1` near `m̄`, and smooth at
`m̄` (`Fitt₁(Ω[A⁄k]) = ⊤`), there exist `r - 1` elements `g : Fin (r - 1) → P₀` in `I₀` and
`y : Fin 1 → Q` that generate `𝔪_Q`, with `I₀ Q = (g)` and `g` forming a regular sequence in `Q`.
-/
theorem local_lci_smooth_of_fittingIdeal_eq_top
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 1 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I₀ ≤ m)
    (a : MvPolynomial (Fin r) k ⧸ I₀)
    (ha : a ∉ m.map (Ideal.Quotient.mk I₀))
    [hSyn : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a)]
    (hfit : let mB := m.map (Ideal.Quotient.mk I₀)
      have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      fittingIdeal (Localization.AtPrime mB) Ω[(Localization.AtPrime mB)⁄k] 1 = ⊤) :
    ∃ (g : Fin (r - 1) → MvPolynomial (Fin r) k) (y : Fin 1 → Localization.AtPrime m),
      (∀ i, g i ∈ I₀) ∧
      maximalIdeal (Localization.AtPrime m) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
          Ideal.span (Set.range y) ∧
      I₀.map (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ∧
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
        (List.ofFn (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) := by
  classical
  let P₀ := MvPolynomial (Fin r) k
  let B := P₀ ⧸ I₀
  let Q := Localization.AtPrime m
  let mB : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  let A := Localization.AtPrime mB
  obtain ⟨c, b₀, _, hmQ, hb₀, hκQ_et⟩ := mvPolynomial_maximal_coordinates m
  obtain ⟨π, hπ_surj, _, hπ_ker⟩ := localization_quotient_surjection (k := k) I₀ m hIm
  -- `ResidueField A ≃ₐ[k] ResidueField Q`, so `ResidueField A` is formally étale over `k`.
  have hκA_et : Algebra.FormallyEtale k (ResidueField A) := by
    let ψ : Q →ₐ[k] ResidueField A := (IsScalarTower.toAlgHom k A (ResidueField A)).comp π
    have hψ_surj : Function.Surjective ψ := residue_surjective.comp hπ_surj
    have hψ_ker : RingHom.ker (ψ : Q →+* ResidueField A) = maximalIdeal Q :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hψ_surj)
    let eκ : ResidueField Q ≃ₐ[k] ResidueField A :=
      (Ideal.quotientEquivAlgOfEq k hψ_ker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)
    exact Algebra.FormallyEtale.of_equiv eκ
  obtain ⟨hsmA, hcot1⟩ :=
    formallySmooth_and_finrank_cotangentSpace_eq_one mB a ha hfit
  -- Pick a finite generating set `f : Fin s → P₀` of `I₀`.
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I₀
  let eS := S.equivFin
  let f : Fin S.card → P₀ := fun j => (eS.symm j : P₀)
  have hf_mem : ∀ j, f j ∈ I₀ := fun j => hS ▸ Ideal.subset_span (eS.symm j).2
  have hf_span : I₀ = Ideal.span (Set.range f) := by
    rw [← hS]
    congr 1
    ext x
    constructor
    · intro hx; exact ⟨eS ⟨x, hx⟩, by simp [f]⟩
    · rintro ⟨j, rfl⟩; exact (eS.symm j).2
  have hker_span : RingHom.ker (π : Q →+* A) =
      Ideal.span (Set.range (algebraMap P₀ Q ∘ f)) := by
    rw [hπ_ker, hf_span, Ideal.map_span, Set.range_comp]
  obtain ⟨T, hTloc, y₀, bW, hcard, h𝔪Q, h𝔪W, hbW, hfW_sq⟩ :=
    TauCeti.exists_minimal_presentation b₀ hmQ hb₀ (π : Q →+* A) hπ_surj hker_span
  have hTcard : T.ncard = r - 1 := by
    rw [hcot1, Fintype.card_fin] at hcard
    omega
  -- Enumerate `T` via `Fin (r - 1)`.
  let eT : Fin (r - 1) ≃ T := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hTcard)).symm
  let g : Fin (r - 1) → P₀ := fun i => f (eT i).1
  have hg_img : (algebraMap P₀ Q ∘ f) '' T = Set.range (algebraMap P₀ Q ∘ g) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨eT.symm ⟨j, hj⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(eT i).1, (eT i).2, rfl⟩
  let y : Fin 1 → Q := fun j => y₀ (Fin.cast hcot1.symm j)
  have hy_range : Set.range y = Set.range y₀ := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hcot1 j, by simp [y]⟩
  have h𝔪Q' : maximalIdeal Q =
      Ideal.span (Set.range (algebraMap P₀ Q ∘ g)) ⊔ Ideal.span (Set.range y) := by
    rw [← hg_img, hy_range]; exact h𝔪Q
  -- `W := Q ⧸ (g)` is formally smooth over `k`.
  let Jg : Ideal Q := Ideal.span (Set.range (algebraMap P₀ Q ∘ g))
  have hJg_eq : Ideal.span ((algebraMap P₀ Q ∘ f) '' T) = Jg := congrArg Ideal.span hg_img
  let W := Q ⧸ Jg
  have hWloc : IsLocalRing W := by
    have _ : IsLocalRing (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) := hTloc
    let heq : (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) ≃+* W := Ideal.quotEquivOfEq hJg_eq
    have _ : Nontrivial W := heq.symm.surjective.nontrivial
    exact IsLocalRing.of_surjective' heq.toRingHom heq.surjective
  have _ : Algebra.FormallySmooth k Q :=
    Algebra.FormallySmooth.comp k P₀ Q
  have hW_sm : Algebra.FormallySmooth k W := by
    refine b₀.formallySmooth_quotient_of_coordinates
      (fun i => hmQ ▸ Ideal.subset_span ⟨i, rfl⟩) hb₀ (by simp; omega) h𝔪Q'
  -- The induced surjection `πW : W →ₐ[k] A` has kernel `≤ 𝔪_W²`, hence `ker πW = ⊥`.
  have hJg_le : Jg ≤ RingHom.ker (π : Q →+* A) := by
    rw [hπ_ker]
    exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      Ideal.mem_map_of_mem _ (hf_mem (eT i).1))
  let πW : W →ₐ[k] A := Ideal.Quotient.liftₐ Jg π fun w hw => hJg_le hw
  have hπW_surj : Function.Surjective πW :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hπ_surj
  have hπW_ker_sq : RingHom.ker (πW : W →+* A) ≤ maximalIdeal W ^ 2 := by
    intro w hw
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hq_ker : q ∈ RingHom.ker (π : Q →+* A) := hw
    rw [hker_span] at hq_ker
    have hq_mem : Ideal.Quotient.mk (Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) q ∈
        maximalIdeal (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) ^ 2 := by
      clear hw
      induction hq_ker using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact hfW_sq j
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
    let heq : (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) ≃+* W := Ideal.quotEquivOfEq hJg_eq
    have hmap_max : (maximalIdeal (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T))).map
        heq.toRingHom = maximalIdeal W :=
      map_maximalIdeal_of_surjective _ heq.surjective
    rw [← hmap_max, ← Ideal.map_pow]
    have hmem := Ideal.mem_map_of_mem heq.toRingHom hq_mem
    change heq (Ideal.Quotient.mk _ q) ∈ _ at hmem
    rwa [Ideal.quotEquivOfEq_mk] at hmem
  have _ : IsNoetherianRing Q := IsLocalization.isNoetherianRing m.primeCompl Q inferInstance
  have _ : IsNoetherianRing W := Ideal.Quotient.isNoetherianRing Jg
  have hπW_ker_bot : RingHom.ker (πW : W →+* A) = ⊥ :=
    ideal_eq_bot_of_formallySmooth_quotient πW hπW_surj hπW_ker_sq
  have hI_eq : I₀.map (algebraMap P₀ Q) = Jg := by
    rw [← hπ_ker]
    refine le_antisymm (fun q hq => ?_) hJg_le
    have h0 : Ideal.Quotient.mk Jg q ∈ RingHom.ker (πW : W →+* A) := hq
    rw [hπW_ker_bot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  -- Show `algebraMap P₀ Q ∘ g` is a regular sequence in the regular local ring `Q`.
  have _ : IsRegularLocalRing Q := TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)
  have hgm : ∀ i, algebraMap P₀ Q (g i) ∈ maximalIdeal Q := fun i =>
    h𝔪Q' ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hym : ∀ j, y j ∈ maximalIdeal Q := fun j =>
    h𝔪Q' ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  -- Gradients of `Sum.elim (algebraMap ∘ g) y` span `κ^r`, hence are linearly independent.
  let δ : Fin r → Derivation k Q Q := fun i => (b₀.coord i).compDer (D k Q)
  have hD : ∀ i j, δ i (algebraMap P₀ Q (MvPolynomial.X j - MvPolynomial.C (c j))) =
      if i = j then 1 else 0 := fun i j => by
    change (b₀.coord i) (D k Q (algebraMap P₀ Q (MvPolynomial.X j - MvPolynomial.C (c j)))) = _
    rw [← hb₀ j]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hspan_top := TauCeti.span_residue_apply_eq_top_of_le_span_sup_sq
    (x := fun i => algebraMap P₀ Q (MvPolynomial.X i - MvPolynomial.C (c i))) (D := δ)
    (fun i => hmQ ▸ Ideal.subset_span ⟨i, rfl⟩) hD
    (Sum.forall.2 ⟨hgm, hym⟩) (by
      rw [Set.Sum.elim_range, Ideal.span_union, ← h𝔪Q']
      exact le_sup_left)
  have hcard_sum : Fintype.card (Fin (r - 1) ⊕ Fin 1) = Fintype.card (Fin r) := by
    simp; omega
  have hli_sum : LinearIndependent (ResidueField Q)
      (fun s : Fin (r - 1) ⊕ Fin 1 => fun i : Fin r =>
        residue Q (δ i (Sum.elim (algebraMap P₀ Q ∘ g) y s))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge
      (by rw [Module.finrank_fintype_fun_eq_card, hcard_sum])
  have hli_g : ∀ c' : Fin (r - 1) → Q,
      ∑ i, c' i * algebraMap P₀ Q (g i) ∈ maximalIdeal Q ^ 2 →
      ∀ i, c' i ∈ maximalIdeal Q := by
    intro c' hc' i
    have hgrad0 : (fun l => residue Q (δ l (∑ j, c' j * algebraMap P₀ Q (g j)))) = 0 :=
      TauCeti.residue_apply_eq_zero_of_mem_sq hc'
    rw [TauCeti.residue_apply_sum_mul c' hgm] at hgrad0
    have hli_sub := hli_sum.comp Sum.inl Sum.inl_injective
    have hc0 := Fintype.linearIndependent_iff.1 hli_sub (fun j => residue Q (c' j)) hgrad0 i
    exact (residue_eq_zero_iff _).1 hc0
  have hreg : RingTheory.Sequence.IsRegular Q (List.ofFn (algebraMap P₀ Q ∘ g)) :=
    isRegular_of_linearIndependent_mod_sq hgm hli_g
  exact ⟨g, y, fun i => hf_mem (eT i).1, h𝔪Q', hI_eq, hreg.toIsWeaklyRegular⟩

/-- Localize the hypersurface presentation from
`exists_hypersurface_localizationAway_of_formallyUnramified` to a formally smooth surjection
`W₁ →ₐ[k] Localization.AtPrime mB` with principal kernel. -/
private theorem exists_local_hypersurface_surjection.{v, u}
    {k : Type v} {B : Type u} [Field k] [CommRing B] [Algebra k B] [Algebra.EssFiniteType k B]
    (mB : Ideal B) [mB.IsPrime]
    (a : B) (ha : a ∉ mB)
    [hSyn : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a)]
    [hUnram : Algebra.FormallyUnramified k (B ⧸ fittingIdeal B Ω[B⁄k] 1)]
    (hfit : fittingIdeal (Localization.AtPrime mB) Ω[(Localization.AtPrime mB)⁄k] 1 ≠ ⊤) :
    ∃ (W₁ : Type v) (_ : CommRing W₁) (_ : Algebra k W₁) (_ : Algebra.FormallySmooth k W₁)
      (π₁ : W₁ →ₐ[k] Localization.AtPrime mB) (f₁ : W₁),
      Function.Surjective π₁ ∧
        RingHom.ker (π₁ : W₁ →+* Localization.AtPrime mB) = Ideal.span {f₁} := by
  classical
  let A := Localization.AtPrime mB
  let B' := Localization.Away a
  have hdisj : Disjoint (Submonoid.powers a : Set B) mB := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let mB' : Ideal B' := mB.map (algebraMap B B')
  have _ : mB'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B' mB inferInstance hdisj
  have hunder : mB'.under B = mB :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisj
  have hprimeCompl : (mB'.under B).primeCompl = mB.primeCompl := by
    ext x; simp [Ideal.mem_primeCompl_iff, hunder]
  have _ : IsLocalization mB.primeCompl (Localization.AtPrime (mB'.under B)) := by
    rw [← hprimeCompl]; infer_instance
  let eA : Localization.AtPrime mB' ≃ₐ[k] A :=
    ((IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (Submonoid.powers a) mB').symm.trans
      (IsLocalization.algEquiv mB.primeCompl
        (Localization.AtPrime (mB'.under B)) A)).restrictScalars k
  have _ : Algebra.EssFiniteType k B' := Algebra.EssFiniteType.comp k B B'
  have _ : Algebra.FormallyUnramified k (B' ⧸ fittingIdeal B' Ω[B'⁄k] 1) :=
    TauCeti.formallyUnramified_localization_quotient_fittingIdeal (K := k) (Submonoid.powers a)
  obtain ⟨ι, σ, hιfin, hσfin, P, hPcard⟩ := hSyn.exists_presentation
  have hσ_nonempty : Nonempty σ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hι1 : Nat.card ι = 1 := by
      rw [hPcard, Nat.card_of_isEmpty, add_zero]
    have hPker : P.ker = ⊥ := by
      rw [← P.span_range_relation_eq_ker]
      have : Set.range P.relation = ∅ := Set.range_eq_empty _
      rw [this, Ideal.span_empty]
    let eB' : MvPolynomial ι k ≃ₐ[k] B' :=
      (AlgEquiv.quotientBot k (MvPolynomial ι k)).symm.trans <|
      (Ideal.quotientEquivAlgOfEq k hPker.symm).trans (P.quotientEquiv.restrictScalars k)
    let _ : Fintype ι := Fintype.ofFinite ι
    have _ : Nontrivial B' :=
      (Ideal.IsPrime.ne_top ‹mB'.IsPrime› |> fun h =>
        nontrivial_of_ne 0 1 (fun h01 => h ((Ideal.eq_top_iff_one _).2 (h01 ▸ mB'.zero_mem))))
    let bB' : Module.Basis ι B' Ω[B'⁄k] :=
      kaehlerBasisOfAlgEquiv eB' (KaehlerDifferential.mvPolynomialBasis k ι)
    have _ : Module.Free B' Ω[B'⁄k] := Module.Free.of_basis bB'
    have _ : Module.Finite B' Ω[B'⁄k] := Module.Finite.of_basis bB'
    have hfinB' : finrank B' Ω[B'⁄k] = 1 := by
      rw [Module.finrank_eq_card_basis bB', ← Nat.card_eq_fintype_card, hι1]
    have hfitt_B' : fittingIdeal B' Ω[B'⁄k] 1 = ⊤ :=
      fittingIdeal_eq_top_iff_finrank_le.2 hfinB'.le
    have hfitt_mB' :
        fittingIdeal (Localization.AtPrime mB') Ω[(Localization.AtPrime mB')⁄k] 1 = ⊤ := by
      rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k B'
        (Localization.AtPrime mB')).fittingIdeal_eq_map 1, hfitt_B', Ideal.map_top]
    have hfitt_A : fittingIdeal A Ω[A⁄k] 1 = ⊤ := by
      rw [fittingIdeal_kaehlerDifferential_eq_map_algEquiv eA, hfitt_mB', Ideal.map_top]
    exact hfit hfitt_A
  obtain ⟨W₁', _, _, hW₁'_std, _, f₁', a', ha', ⟨eW₁'⟩⟩ :=
    P.exists_hypersurface_localizationAway_of_formallyUnramified hPcard mB'
  have hdisj' : Disjoint (Submonoid.powers a' : Set B') mB' := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let B'' := Localization.Away a'
  let mB'' : Ideal B'' := mB'.map (algebraMap B' B'')
  have _ : mB''.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B'' mB' inferInstance hdisj'
  have hunder' : mB''.under B' = mB' :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisj'
  have hprimeCompl' : (mB''.under B').primeCompl = mB'.primeCompl := by
    ext x; simp [Ideal.mem_primeCompl_iff, hunder']
  have _ : IsLocalization mB'.primeCompl (Localization.AtPrime (mB''.under B')) := by
    rw [← hprimeCompl']; infer_instance
  let eA' : Localization.AtPrime mB'' ≃ₐ[k] A :=
    (((IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (Submonoid.powers a') mB'').symm.trans
      (IsLocalization.algEquiv mB'.primeCompl (Localization.AtPrime (mB''.under B'))
        (Localization.AtPrime mB'))).restrictScalars k).trans eA
  let q_surj : W₁' →ₐ[k] B'' := eW₁'.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {f₁'}))
  let qR : W₁' →+* B'' := q_surj.toRingHom
  have hq_surj : Function.Surjective qR := eW₁'.surjective.comp Ideal.Quotient.mk_surjective
  have hq_ker : RingHom.ker qR = Ideal.span {f₁'} := by
    ext x
    change eW₁' (Ideal.Quotient.mk (Ideal.span {f₁'}) x) = 0 ↔ x ∈ Ideal.span {f₁'}
    rw [map_eq_zero_iff eW₁' eW₁'.injective, Ideal.Quotient.eq_zero_iff_mem]
  let p₁ : Ideal W₁' := mB''.comap qR
  have _ : p₁.IsPrime := Ideal.IsPrime.comap _
  let W₁ := Localization.AtPrime p₁
  have _ : Algebra.IsStandardSmooth k W₁' := hW₁'_std.isStandardSmooth
  have _ : Algebra.FormallyEtale W₁' W₁ := Algebra.FormallyEtale.of_isLocalization p₁.primeCompl
  have _ : Algebra.FormallySmooth k W₁ := Algebra.FormallySmooth.comp k W₁' W₁
  have hT₁ : p₁.primeCompl.map qR = mB''.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective qR hq_surj mB''
  have _ : IsLocalization (p₁.primeCompl.map qR) (Localization.AtPrime mB'') := by
    rw [hT₁]; infer_instance
  let π₁₀ : W₁ →+* Localization.AtPrime mB'' :=
    IsLocalization.map (Localization.AtPrime mB'') qR (hT₁.symm ▸ p₁.primeCompl.le_comap_map)
  let π₁' : W₁ →ₐ[k] Localization.AtPrime mB'' :=
    { π₁₀ with
      commutes' := fun x => by
        change IsLocalization.map (Localization.AtPrime mB'') qR _ (algebraMap k W₁ x) = _
        rw [IsScalarTower.algebraMap_apply k W₁' W₁, IsLocalization.map_eq]
        change algebraMap B'' _ (q_surj (algebraMap k W₁' x)) = _
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  let π₁ : W₁ →ₐ[k] A := eA'.toAlgHom.comp π₁'
  have hπ₁_surj : Function.Surjective π₁ :=
    eA'.surjective.comp (IsLocalization.map_surjective_of_surjective _ _ _ hq_surj)
  have hπ₁_ker : RingHom.ker (π₁ : W₁ →+* A) = Ideal.span {algebraMap W₁' W₁ f₁'} := by
    have h1 : RingHom.ker (π₁ : W₁ →+* A) = RingHom.ker π₁₀ := by
      ext x
      change eA' (π₁₀ x) = 0 ↔ π₁₀ x = 0
      exact map_eq_zero_iff eA' eA'.injective
    rw [h1]
    have hk := IsLocalization.ker_map (S := W₁) (Localization.AtPrime mB'') qR hT₁
    rw [hq_ker, Ideal.map_span, Set.image_singleton] at hk
    exact hk
  exact ⟨W₁, inferInstance, inferInstance, inferInstance, π₁, algebraMap W₁' W₁ f₁',
    hπ₁_surj, hπ₁_ker⟩

/-- Helper: given a formally smooth local ring `Q` with coordinates `x : Fin r → Q`, a quotient
`W = Q ⧸ (gQ)` with coordinates `y : Fin 2 → Q`, and a nodal hypersurface `W ⧸ (ḡQ') ≃ₐ[k] A`,
deduce that `(gQ, gQ')` is a weakly regular sequence in `Q` and the Jacobian ideal of `ḡQ'` in
`W` equals `maximalIdeal W`. -/
private theorem local_lci_node_jacobian_and_regular
    {k Q A : Type*} [Field k] [CommRing Q] [IsLocalRing Q] [Algebra k Q]
    [Algebra.FormallySmooth k Q] [Algebra.EssFiniteType k Q]
    [CommRing A] [Algebra k A] [Module.Finite A Ω[A⁄k]]
    {r c : ℕ} (hrc : c + 2 = r)
    (x : Fin r → Q) (b₀ : Module.Basis (Fin r) Q Ω[Q⁄k])
    (hmQ : maximalIdeal Q = Ideal.span (Set.range x))
    (hb₀ : ∀ i, b₀ i = D k Q (x i))
    (gQ : Fin c → Q) (gQ' : Q) (y : Fin 2 → Q)
    (h𝔪Q' : maximalIdeal Q = Ideal.span (Set.range gQ) ⊔ Ideal.span (Set.range y))
    [hWloc : IsLocalRing (Q ⧸ Ideal.span (Set.range gQ))]
    [Algebra.FormallySmooth k (Q ⧸ Ideal.span (Set.range gQ))]
    [Algebra.EssFiniteType k (Q ⧸ Ideal.span (Set.range gQ))]
    (bW : Module.Basis (Fin 2) (Q ⧸ Ideal.span (Set.range gQ))
      Ω[(Q ⧸ Ideal.span (Set.range gQ))⁄k])
    (h𝔪W : maximalIdeal (Q ⧸ Ideal.span (Set.range gQ)) =
      Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span (Set.range gQ)) ∘ y)))
    (hbW : ∀ j, bW j =
      D k (Q ⧸ Ideal.span (Set.range gQ)) (Ideal.Quotient.mk (Ideal.span (Set.range gQ)) (y j)))
    (eWA : ((Q ⧸ Ideal.span (Set.range gQ)) ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.span (Set.range gQ)) gQ'}) ≃ₐ[k] A)
    [Algebra.FormallyUnramified k (A ⧸ fittingIdeal A Ω[A⁄k] 1)]
    (hfit : fittingIdeal A Ω[A⁄k] 1 ≠ ⊤) :
    let Jg : Ideal Q := Ideal.span (Set.range gQ)
    RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn gQ ++ [gQ']) ∧
      Ideal.span (insert (Ideal.Quotient.mk Jg gQ')
        (Set.range fun j : Fin 2 =>
          (bW.coord j).compDer (D k (Q ⧸ Jg)) (Ideal.Quotient.mk Jg gQ'))) =
        maximalIdeal (Q ⧸ Jg) := by
  classical
  let Jg : Ideal Q := Ideal.span (Set.range gQ)
  let W := Q ⧸ Jg
  set gW : W := Ideal.Quotient.mk Jg gQ'
  have _ : Module.Finite (W ⧸ Ideal.span {gW}) Ω[(W ⧸ Ideal.span {gW})⁄k] := by
    have _ : Module.Finite (W ⧸ Ideal.span {gW}) ((W ⧸ Ideal.span {gW}) ⊗[W] Ω[W⁄k]) :=
      Module.Finite.of_basis (Algebra.TensorProduct.basis (W ⧸ Ideal.span {gW}) bW)
    exact Module.Finite.of_surjective (KaehlerDifferential.mapBaseChange k W _)
      (KaehlerDifferential.mapBaseChange_surjective k W _ Ideal.Quotient.mk_surjective)
  have hfit_W : fittingIdeal (W ⧸ Ideal.span {gW}) Ω[(W ⧸ Ideal.span {gW})⁄k] 1 ≠ ⊤ := by
    intro htop
    have h1 := fittingIdeal_kaehlerDifferential_eq_map_algEquiv eWA 1
    rw [htop, Ideal.map_top] at h1
    exact hfit h1
  have _ : Algebra.FormallyUnramified k ((W ⧸ Ideal.span {gW}) ⧸
      fittingIdeal (W ⧸ Ideal.span {gW}) Ω[(W ⧸ Ideal.span {gW})⁄k]
        (Fintype.card (Fin 2) - 1)) := by
    let eFit : ((W ⧸ Ideal.span {gW}) ⧸
        fittingIdeal (W ⧸ Ideal.span {gW}) Ω[(W ⧸ Ideal.span {gW})⁄k] 1) ≃ₐ[k]
        (A ⧸ fittingIdeal A Ω[A⁄k] 1) :=
      Ideal.quotientEquivAlg _ _ eWA (fittingIdeal_kaehlerDifferential_eq_map_algEquiv eWA 1)
    exact Algebra.FormallyUnramified.of_equiv eFit.symm
  have hhess := TauCeti.mem_maximalIdeal_sq_and_isUnit_det_hessian_of_formallyUnramified
    (K := k) (P := W) (f := gW) bW h𝔪W hbW hfit_W
  have hjac : Ideal.span (insert gW (Set.range fun j : Fin 2 =>
      (bW.coord j).compDer (D k W) gW)) = maximalIdeal W := by
    have h1 := (TauCeti.comap_fittingIdeal_kaehlerDifferential_eq_maximalIdeal_iff
      (K := k) (P := W) (f := gW) bW h𝔪W hbW).2 hhess
    rw [TauCeti.comap_fittingIdeal_kaehlerDifferential_quotient_span_singleton gW bW] at h1
    exact h1
  have _ : IsRegularLocalRing Q := TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)
  have _ : IsRegularLocalRing W := TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)
  have hgm : ∀ i, gQ i ∈ maximalIdeal Q := fun i =>
    h𝔪Q' ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hym : ∀ j, y j ∈ maximalIdeal Q := fun j =>
    h𝔪Q' ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  let δ : Fin r → Derivation k Q Q := fun i => (b₀.coord i).compDer (D k Q)
  have hD : ∀ i j, δ i (x j) = if i = j then 1 else 0 := fun i j => by
    change (b₀.coord i) (D k Q (x j)) = _
    rw [← hb₀ j]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hspan_top := TauCeti.span_residue_apply_eq_top_of_le_span_sup_sq
    (x := x) (D := δ) (fun i => hmQ ▸ Ideal.subset_span ⟨i, rfl⟩) hD
    (Sum.forall.2 ⟨hgm, hym⟩) (by
      rw [Set.Sum.elim_range, Ideal.span_union, ← h𝔪Q']
      exact le_sup_left)
  have hcard_sum : Fintype.card (Fin c ⊕ Fin 2) = Fintype.card (Fin r) := by
    simp [hrc]
  have hli_sum : LinearIndependent (ResidueField Q)
      (fun s : Fin c ⊕ Fin 2 => fun i : Fin r => residue Q (δ i (Sum.elim gQ y s))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge
      (by rw [Module.finrank_fintype_fun_eq_card, hcard_sum])
  have hli_g : ∀ c' : Fin c → Q,
      ∑ i, c' i * gQ i ∈ maximalIdeal Q ^ 2 → ∀ i, c' i ∈ maximalIdeal Q := by
    intro c' hc' i
    have hgrad0 : (fun l => residue Q (δ l (∑ j, c' j * gQ j))) = 0 :=
      TauCeti.residue_apply_eq_zero_of_mem_sq hc'
    rw [TauCeti.residue_apply_sum_mul c' hgm] at hgrad0
    have hli_sub := hli_sum.comp Sum.inl Sum.inl_injective
    have hc0 := Fintype.linearIndependent_iff.1 hli_sub (fun j => residue Q (c' j)) hgrad0 i
    exact (residue_eq_zero_iff _).1 hc0
  have hreg_g : RingTheory.Sequence.IsRegular Q (List.ofFn gQ) :=
    isRegular_of_linearIndependent_mod_sq hgm hli_g
  have hgW_ne : gW ≠ 0 := by
    intro h0
    have hdet0 : (TauCeti.hessian (fun i => (bW.coord i).compDer (D k W)) gW).det = 0 := by
      have hm0 : TauCeti.hessian (fun i => (bW.coord i).compDer (D k W)) gW = 0 := by
        ext i j; simp [h0]
      rw [hm0, Matrix.det_zero]
    rw [hdet0] at hhess
    exact not_isUnit_zero hhess.2
  have hreg_gW : IsSMulRegular W gW := fun u v huv => mul_left_cancel₀ hgW_ne huv
  have hreg_all : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn gQ ++ [gQ']) := by
    rw [RingTheory.Sequence.isWeaklyRegular_append_iff']
    refine ⟨hreg_g.toIsWeaklyRegular, ?_⟩
    have hofList : Ideal.ofList (List.ofFn gQ) = Jg := by
      rw [Ideal.ofList]
      congr 1
      ext z
      simp [Set.mem_range]
    have hsmul : (Ideal.ofList (List.ofFn gQ) • (⊤ : Submodule Q Q)) = Jg := by
      rw [hofList, Ideal.smul_eq_mul, Ideal.mul_top]
    let eQ : (Q ⧸ (Ideal.ofList (List.ofFn gQ) • (⊤ : Submodule Q Q))) ≃ₗ[Q] W :=
      Submodule.quotEquivOfEq _ _ hsmul
    rw [List.map_singleton, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    intro u v huv
    apply eQ.injective
    have huv' : eQ (Ideal.Quotient.mk (Ideal.ofList (List.ofFn gQ)) gQ' • u) =
        eQ (Ideal.Quotient.mk (Ideal.ofList (List.ofFn gQ)) gQ' • v) := congrArg eQ huv
    have hsmul_eQ : ∀ z, eQ (Ideal.Quotient.mk (Ideal.ofList (List.ofFn gQ)) gQ' • z) =
        gW * eQ z := fun z => by
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rfl
    rw [hsmul_eQ, hsmul_eQ] at huv'
    exact hreg_gW huv'
  exact ⟨hreg_all, hjac⟩

/-- First half of `local_lci_node_of_fittingIdeal_ne_top`: extract `r - 2` ambient equations `g`
and 2 complementary coordinates `y` giving a formally smooth local surface quotient `W = Q ⧸ (g)`
mapping onto `A` with kernel inside `𝔪_W²`. -/
private theorem exists_node_surface_quotient
    {k : Type*} [Field k] {r : ℕ} (hr : 2 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal]
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (π : Localization.AtPrime m →ₐ[k] A)
    (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker (π : Localization.AtPrime m →+* A) =
      I₀.map (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)))
    (hcot2 : finrank (ResidueField A) (CotangentSpace A) = 2)
    (c : Fin r → k)
    (b₀ : Module.Basis (Fin r) (Localization.AtPrime m) Ω[(Localization.AtPrime m)⁄k])
    (hmQ : maximalIdeal (Localization.AtPrime m) =
      Ideal.span (Set.range fun i : Fin r =>
        algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)
          (MvPolynomial.X i - MvPolynomial.C (c i))))
    (hb₀ : ∀ i : Fin r,
      b₀ i = D k (Localization.AtPrime m)
        (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)
          (MvPolynomial.X i - MvPolynomial.C (c i)))) :
    ∃ (g : Fin (r - 2) → MvPolynomial (Fin r) k) (y : Fin 2 → Localization.AtPrime m),
      (∀ i, g i ∈ I₀) ∧
      maximalIdeal (Localization.AtPrime m) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
          Ideal.span (Set.range y) ∧
      let Jg : Ideal (Localization.AtPrime m) :=
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g))
      Jg ≤ RingHom.ker (π : Localization.AtPrime m →+* A) ∧
      ∃ (hWloc : IsLocalRing (Localization.AtPrime m ⧸ Jg))
        (bW : Module.Basis (Fin 2) (Localization.AtPrime m ⧸ Jg)
          Ω[(Localization.AtPrime m ⧸ Jg)⁄k]),
        have _ := hWloc
        Algebra.FormallySmooth k (Localization.AtPrime m ⧸ Jg) ∧
        maximalIdeal (Localization.AtPrime m ⧸ Jg) =
          Ideal.span (Set.range (Ideal.Quotient.mk Jg ∘ y)) ∧
        (∀ j, bW j = D k (Localization.AtPrime m ⧸ Jg) (Ideal.Quotient.mk Jg (y j))) ∧
        (∀ q ∈ RingHom.ker (π : Localization.AtPrime m →+* A),
          Ideal.Quotient.mk Jg q ∈ maximalIdeal (Localization.AtPrime m ⧸ Jg) ^ 2) := by
  classical
  let P₀ := MvPolynomial (Fin r) k
  let Q := Localization.AtPrime m
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I₀
  let eS := S.equivFin
  let f : Fin S.card → P₀ := fun j => (eS.symm j : P₀)
  have hf_mem : ∀ j, f j ∈ I₀ := fun j => hS ▸ Ideal.subset_span (eS.symm j).2
  have hf_span : I₀ = Ideal.span (Set.range f) := by
    rw [← hS]
    congr 1
    ext x
    constructor
    · intro hx; exact ⟨eS ⟨x, hx⟩, by simp [f]⟩
    · rintro ⟨j, rfl⟩; exact (eS.symm j).2
  have hker_span : RingHom.ker (π : Q →+* A) =
      Ideal.span (Set.range (algebraMap P₀ Q ∘ f)) := by
    rw [hπ_ker, hf_span, Ideal.map_span, Set.range_comp]
  obtain ⟨T, hTloc, y₀, bW₀, hcard, h𝔪Q, _, hbW₀, hfW_sq⟩ :=
    TauCeti.exists_minimal_presentation b₀ hmQ hb₀ (π : Q →+* A) hπ_surj hker_span
  have hTcard : T.ncard = r - 2 := by
    rw [hcot2, Fintype.card_fin] at hcard
    omega
  let eT : Fin (r - 2) ≃ T := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hTcard)).symm
  let g : Fin (r - 2) → P₀ := fun i => f (eT i).1
  have hg_img : (algebraMap P₀ Q ∘ f) '' T = Set.range (algebraMap P₀ Q ∘ g) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨eT.symm ⟨j, hj⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(eT i).1, (eT i).2, rfl⟩
  let y : Fin 2 → Q := fun j => y₀ (Fin.cast hcot2.symm j)
  have hy_range : Set.range y = Set.range y₀ := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hcot2 j, by simp [y]⟩
  have h𝔪Q' : maximalIdeal Q =
      Ideal.span (Set.range (algebraMap P₀ Q ∘ g)) ⊔ Ideal.span (Set.range y) := by
    rw [← hg_img, hy_range]; exact h𝔪Q
  let Jg : Ideal Q := Ideal.span (Set.range (algebraMap P₀ Q ∘ g))
  have hJg_eq : Ideal.span ((algebraMap P₀ Q ∘ f) '' T) = Jg := congrArg Ideal.span hg_img
  let W := Q ⧸ Jg
  have hWloc : IsLocalRing W := by
    have _ : IsLocalRing (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) := hTloc
    let heq : (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) ≃+* W := Ideal.quotEquivOfEq hJg_eq
    have _ : Nontrivial W := heq.symm.surjective.nontrivial
    exact IsLocalRing.of_surjective' heq.toRingHom heq.surjective
  have _ : Algebra.FormallySmooth k Q := Algebra.FormallySmooth.comp k P₀ Q
  have hW_sm : Algebra.FormallySmooth k W :=
    b₀.formallySmooth_quotient_of_coordinates
      (fun i => hmQ ▸ Ideal.subset_span ⟨i, rfl⟩) hb₀ (by simp; omega) h𝔪Q'
  have hJg_le : Jg ≤ RingHom.ker (π : Q →+* A) := by
    rw [hπ_ker]
    exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      Ideal.mem_map_of_mem _ (hf_mem (eT i).1))
  have h𝔪W : maximalIdeal W = Ideal.span (Set.range (Ideal.Quotient.mk Jg ∘ y)) :=
    TauCeti.IsLocalRing.maximalIdeal_quotient_eq_span_range h𝔪Q'
  have hker_sq : ∀ q ∈ RingHom.ker (π : Q →+* A),
      Ideal.Quotient.mk Jg q ∈ maximalIdeal W ^ 2 := by
    intro q hq_ker
    rw [hker_span] at hq_ker
    have hq_mem : Ideal.Quotient.mk (Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) q ∈
        maximalIdeal (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) ^ 2 := by
      induction hq_ker using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact hfW_sq j
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
    let heq : (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T)) ≃+* W := Ideal.quotEquivOfEq hJg_eq
    have hmap_max : (maximalIdeal (Q ⧸ Ideal.span ((algebraMap P₀ Q ∘ f) '' T))).map
        heq.toRingHom = maximalIdeal W :=
      map_maximalIdeal_of_surjective _ heq.surjective
    rw [← hmap_max, ← Ideal.map_pow]
    have hmem := Ideal.mem_map_of_mem heq.toRingHom hq_mem
    change heq (Ideal.Quotient.mk _ q) ∈ _ at hmem
    rwa [Ideal.quotEquivOfEq_mk] at hmem
  let bW : Module.Basis (Fin 2) W Ω[W⁄k] :=
    (kaehlerBasisOfAlgEquiv (Ideal.quotientEquivAlgOfEq k hJg_eq) bW₀).reindex (finCongr hcot2)
  have hbW : ∀ j : Fin 2, bW j = D k W (Ideal.Quotient.mk Jg (y j)) := fun j =>
    kaehlerBasis_quotientEquivAlgOfEq_reindex_D hJg_eq hcot2 bW₀ y₀ hbW₀ j
  exact ⟨g, y, fun i => hf_mem (eT i).1, h𝔪Q', hJg_le, hWloc, bW, hW_sm, h𝔪W, hbW, hker_sq⟩

/-- **Local LCI presentation at a nodal point of a curve in `𝔸ʳ`.**
Given `I₀ ≤ m` maximal in `P₀ = MvPolynomial (Fin r) k` (`[Field k] [IsAlgClosed k]`, `2 ≤ r`)
with `B = P₀ ⧸ I₀`, locally standard syntomic of relative dimension `1` near `m̄`, unramified
singular locus `B ⧸ Fitt₁(Ω[B⁄k])`, and `m̄` singular (`Fitt₁(Ω[A⁄k]) ≠ ⊤`), there exist:
- `g : Fin (r - 2) → P₀` in `I₀`,
- `g' : P₀` in `I₀`,
- `y : Fin 2 → Q` (where `Q = Localization.AtPrime m`),
such that:
1. `𝔪_Q = (g) + (y₀, y₁)`,
2. **`algebraMap P₀ Q g' ∈ (y₀, y₁)²` ALREADY IN `Q`** (not just modulo `(g)`),
3. `I₀ Q = (g) + (g')`,
4. `(g₀, ..., g_{r-3}, g')` is a weakly regular sequence in `Q`,
5. On `W = Q ⧸ (g)`, `y₀, y₁` are local coordinates with basis `bW` of `Ω[W⁄k]` and the Jacobian
   ideal `(ḡ', ∂₀ ḡ', ∂₁ ḡ')` equals `𝔪_W`. -/
theorem local_lci_node_of_fittingIdeal_ne_top
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I₀ ≤ m)
    (a : MvPolynomial (Fin r) k ⧸ I₀)
    (ha : a ∉ m.map (Ideal.Quotient.mk I₀))
    [hSyn : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a)]
    [hUnram : Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀) Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1)]
    (hfit : let mB := m.map (Ideal.Quotient.mk I₀)
      have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      fittingIdeal (Localization.AtPrime mB) Ω[(Localization.AtPrime mB)⁄k] 1 ≠ ⊤) :
    ∃ (g : Fin (r - 2) → MvPolynomial (Fin r) k) (g' : MvPolynomial (Fin r) k)
      (y : Fin 2 → Localization.AtPrime m),
      (∀ i, g i ∈ I₀) ∧ g' ∈ I₀ ∧
      maximalIdeal (Localization.AtPrime m) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
          Ideal.span (Set.range y) ∧
      algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g' ∈
        Ideal.span (Set.range y) ^ 2 ∧
      I₀.map (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
          Ideal.span {algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'} ∧
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
        (List.ofFn (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g) ++
          [algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g']) ∧
      let Jg : Ideal (Localization.AtPrime m) :=
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g))
      ∃ (hWloc : IsLocalRing (Localization.AtPrime m ⧸ Jg))
        (bW : Module.Basis (Fin 2) (Localization.AtPrime m ⧸ Jg)
          Ω[(Localization.AtPrime m ⧸ Jg)⁄k]),
        have _ := hWloc
        maximalIdeal (Localization.AtPrime m ⧸ Jg) =
          Ideal.span (Set.range (Ideal.Quotient.mk Jg ∘ y)) ∧
        (∀ j, bW j = D k (Localization.AtPrime m ⧸ Jg) (Ideal.Quotient.mk Jg (y j))) ∧
        Ideal.span (insert
          (Ideal.Quotient.mk Jg (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'))
          (Set.range fun j : Fin 2 => (bW.coord j).compDer (D k (Localization.AtPrime m ⧸ Jg))
            (Ideal.Quotient.mk Jg
              (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g')))) =
          maximalIdeal (Localization.AtPrime m ⧸ Jg) := by
  classical
  let P₀ := MvPolynomial (Fin r) k
  let B := P₀ ⧸ I₀
  let Q := Localization.AtPrime m
  let mB : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  let A := Localization.AtPrime mB
  have _ : Algebra.EssFiniteType k B := inferInstance
  have _ : Algebra.EssFiniteType k A := Algebra.EssFiniteType.comp k B A
  have _ : Algebra.FormallyUnramified k (A ⧸ fittingIdeal A Ω[A⁄k] 1) :=
    TauCeti.formallyUnramified_localization_quotient_fittingIdeal (K := k) mB.primeCompl
  have hcot2 : finrank (ResidueField A) (CotangentSpace A) = 2 :=
    TauCeti.finrank_cotangentSpace_eq_two (K := k) (A := A) hfit
  obtain ⟨c, b₀, _, hmQ, hb₀, _⟩ := mvPolynomial_maximal_coordinates m
  obtain ⟨π, hπ_surj, _, hπ_ker⟩ := localization_quotient_surjection (k := k) I₀ m hIm
  obtain ⟨g, y, hg_mem, h𝔪Q', hJg_le, hWloc, bW, hW_sm, h𝔪W, hbW, hker_sq⟩ :=
    exists_node_surface_quotient hr I₀ m π hπ_surj hπ_ker hcot2 c b₀ hmQ hb₀
  let Jg : Ideal Q := Ideal.span (Set.range (algebraMap P₀ Q ∘ g))
  let W := Q ⧸ Jg
  have _ : IsLocalRing W := hWloc
  have _ : Algebra.FormallySmooth k Q := Algebra.FormallySmooth.comp k P₀ Q
  have _ : Algebra.FormallySmooth k W := hW_sm
  have hπW_ex : ∃ πW : W →ₐ[k] A,
      (∀ q : Q, πW (Ideal.Quotient.mk Jg q) = π q) ∧
      Function.Surjective πW ∧
      RingHom.ker (πW : W →+* A) ≤ maximalIdeal W ^ 2 := by
    refine ⟨Ideal.Quotient.liftₐ Jg π fun w hw => hJg_le hw, fun _ => rfl,
      Ideal.Quotient.lift_surjective_of_surjective _ _ hπ_surj, fun w hw => ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact hker_sq q hw
  obtain ⟨πW, hπW_mk, hπW_surj, hπW_ker_sq⟩ := hπW_ex
  obtain ⟨W₁, _, _, _, π₁, f₁, hπ₁_surj, hπ₁_ker⟩ :=
    exists_local_hypersurface_surjection mB a ha hfit
  have _ : IsNoetherianRing Q := IsLocalization.isNoetherianRing m.primeCompl Q inferInstance
  have _ : IsNoetherianRing W := Ideal.Quotient.isNoetherianRing Jg
  obtain ⟨fW, hfW⟩ := ideal_eq_span_singleton_of_formallySmooth_quotient
    πW hπW_surj hπW_ker_sq π₁ hπ₁_surj hπ₁_ker
  have hfW_mem_sq : fW ∈ maximalIdeal W ^ 2 :=
    hπW_ker_sq (hfW.symm ▸ Ideal.mem_span_singleton_self fW)
  have h𝔪W_sq : maximalIdeal W ^ 2 =
      (Ideal.span (Set.range y) ^ 2).map (Ideal.Quotient.mk Jg) := by
    rw [h𝔪W, Ideal.map_pow, Ideal.map_span]
    congr 2
    exact Set.range_comp (Ideal.Quotient.mk Jg) y
  rw [h𝔪W_sq] at hfW_mem_sq
  have hlift_ex : ∃ q' ∈ Ideal.span (Set.range y) ^ 2, Ideal.Quotient.mk Jg q' = fW := by
    rw [Ideal.map_eq_submodule_map] at hfW_mem_sq
    obtain ⟨q', hq', hq'_mk⟩ := hfW_mem_sq
    exact ⟨q', hq', hq'_mk⟩
  obtain ⟨q', hq'_sq, hq'_mk⟩ := hlift_ex
  have hq'_I : q' ∈ I₀.map (algebraMap P₀ Q) := by
    rw [← hπ_ker]
    change π q' = 0
    rw [← hπW_mk q', hq'_mk]
    have hfW_ker : fW ∈ RingHom.ker (πW : W →+* A) := hfW.symm ▸ Ideal.mem_span_singleton_self fW
    exact hfW_ker
  rw [IsLocalization.mem_map_algebraMap_iff m.primeCompl Q] at hq'_I
  obtain ⟨⟨⟨g', hg'_I₀⟩, s⟩, hsg'⟩ := hq'_I
  have hg'_eq : algebraMap P₀ Q g' = algebraMap P₀ Q (s : P₀) * q' := by
    simpa [mul_comm] using hsg'.symm
  have hg'_sq : algebraMap P₀ Q g' ∈ Ideal.span (Set.range y) ^ 2 := by
    rw [hg'_eq]
    exact Ideal.mul_mem_left _ _ hq'_sq
  have hs_unit : IsUnit (algebraMap P₀ Q (s : P₀)) := IsLocalization.map_units Q s
  have hfW_eq_g' : Ideal.span {fW} =
      Ideal.span {Ideal.Quotient.mk Jg (algebraMap P₀ Q g')} := by
    rw [hg'_eq, map_mul, hq'_mk]
    have hu : IsUnit (Ideal.Quotient.mk Jg (algebraMap P₀ Q (s : P₀))) := hs_unit.map _
    exact (Ideal.span_singleton_mul_left_unit hu fW).symm
  have hI_eq : I₀.map (algebraMap P₀ Q) = Jg ⊔ Ideal.span {algebraMap P₀ Q g'} := by
    rw [← hπ_ker]
    ext q
    constructor
    · intro hq
      have hmk :
          Ideal.Quotient.mk Jg q ∈ Ideal.span {Ideal.Quotient.mk Jg (algebraMap P₀ Q g')} := by
        rw [← hfW_eq_g', ← hfW]
        change πW (Ideal.Quotient.mk Jg q) = 0
        rw [hπW_mk]
        exact hq
      rw [Ideal.mem_span_singleton] at hmk
      obtain ⟨w, hw⟩ := hmk
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective w
      have hsub : q - algebraMap P₀ Q g' * r' ∈ Jg := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, sub_self]
      have hq_eq : q = (q - algebraMap P₀ Q g' * r') + algebraMap P₀ Q g' * r' := by abel
      rw [hq_eq]
      exact Submodule.add_mem_sup hsub (Ideal.mul_mem_right r' _ (Ideal.subset_span rfl))
    · intro hq
      refine Submodule.mem_sup.1 hq |> fun ⟨u, hu, v, hv, huv⟩ => ?_
      rw [← huv]
      refine add_mem (hJg_le hu) ?_
      have hv' : v ∈ Ideal.span {algebraMap P₀ Q g'} := hv
      rw [Ideal.mem_span_singleton] at hv'
      obtain ⟨w, rfl⟩ := hv'
      exact Ideal.mul_mem_right _ _ (hπ_ker.symm ▸ Ideal.mem_map_of_mem _ hg'_I₀)
  have heWA : Nonempty ((W ⧸ Ideal.span {Ideal.Quotient.mk Jg (algebraMap P₀ Q g')}) ≃ₐ[k] A) :=
    ⟨(Ideal.quotientEquivAlgOfEq k (hfW_eq_g'.symm.trans hfW.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective hπW_surj)⟩
  obtain ⟨eWA⟩ := heWA
  have _ : Algebra.EssFiniteType k Q := Algebra.EssFiniteType.comp k P₀ Q
  have _ : Algebra.EssFiniteType k W := Algebra.EssFiniteType.comp k Q W
  obtain ⟨hreg_all, hjac⟩ := local_lci_node_jacobian_and_regular (by omega : (r - 2) + 2 = r)
    (fun i => algebraMap P₀ Q (MvPolynomial.X i - MvPolynomial.C (c i))) b₀ hmQ hb₀
    (algebraMap P₀ Q ∘ g) (algebraMap P₀ Q g') y h𝔪Q' bW h𝔪W hbW eWA hfit
  exact ⟨g, g', y, hg_mem, hg'_I₀, h𝔪Q', hg'_sq, hI_eq, hreg_all,
    hWloc, bW, h𝔪W, hbW, hjac⟩

/-- **Nodal curve charts in `𝔸ʳ` are locally complete intersections (`IsLocallyRegularIdeal`).** -/
theorem isLocallyRegularIdeal_of_nodal
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (hsyn : ∀ (q : Ideal (MvPolynomial (Fin r) k ⧸ I₀)) [q.IsPrime],
      ∃ a : MvPolynomial (Fin r) k ⧸ I₀, a ∉ q ∧
        TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a))
    [hUnram : Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀) Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1)] :
    IsLocallyRegularIdeal I₀ := by
  classical
  intro m hm hIm
  let P₀ := MvPolynomial (Fin r) k
  let B := P₀ ⧸ I₀
  let mB : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  obtain ⟨a, ha, hSyn⟩ := hsyn mB
  by_cases hfit : fittingIdeal (Localization.AtPrime mB) Ω[(Localization.AtPrime mB)⁄k] 1 = ⊤
  · obtain ⟨g, _, _, _, hI_eq, hreg⟩ :=
      local_lci_smooth_of_fittingIdeal_eq_top (by omega) I₀ m hIm a ha hfit
    exact ⟨r - 1, algebraMap P₀ (Localization.AtPrime m) ∘ g, hI_eq, hreg⟩
  · obtain ⟨g, g', _, _, _, _, _, hI_eq, hreg, _⟩ :=
      local_lci_node_of_fittingIdeal_ne_top hr I₀ m hIm a ha hfit
    let G : Fin ((r - 2) + 1) → Localization.AtPrime m :=
      Fin.snoc (algebraMap P₀ (Localization.AtPrime m) ∘ g)
        (algebraMap P₀ (Localization.AtPrime m) g')
    have hrange : Set.range G =
        Set.range (algebraMap P₀ (Localization.AtPrime m) ∘ g) ∪
          {algebraMap P₀ (Localization.AtPrime m) g'} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ ?_ i
        · exact Or.inr (by simp [G])
        · intro j; exact Or.inl ⟨j, by simp [G]⟩
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, by simp [G]⟩
        · exact ⟨Fin.last _, by simp [G]⟩
    have hofFn : List.ofFn G =
        List.ofFn (algebraMap P₀ (Localization.AtPrime m) ∘ g) ++
          [algebraMap P₀ (Localization.AtPrime m) g'] := by
      rw [List.ofFn_succ_last]
      simp only [G, Fin.snoc_castSucc, Fin.snoc_last]
    refine ⟨(r - 2) + 1, G, ?_, hofFn ▸ hreg⟩
    rw [hI_eq, hrange, Ideal.span_union]

end TauCeti.AlgebraicGeometry.BrillNoetherModuli

