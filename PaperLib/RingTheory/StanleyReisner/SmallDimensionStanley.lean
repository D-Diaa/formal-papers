/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.StanleyDepth.IntervalPartition
public import PaperLib.RingTheory.StanleyReisner.MonomialSize
public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.Combinatorics.Hall.Basic
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.StanleyDepth.Freeness
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Stanley Depth in Dimension Two and Cohen–Macaulay Graded Depth

This module establishes small-dimension Stanley depth bounds and Cohen–Macaulay graded-depth
identities for monomial ideals and subquotients in `MvPolynomial σ K` over a field `K` on
finitely many variables `σ`.

## Main results

* `PaperLib.MvPolynomial.mvPolyGradedDepth_subquotient_le_of_dim_le` and
  `PaperLib.MvPolynomial.mvPolyGradedDepth_quotient_le_of_dim_le`: upper bound
  `mvPolyGradedDepth ≤ d` when every squarefree monomial in `J \ I` (or outside `I`) involves at
  most `d` variables.
* `PaperLib.MvPolynomial.stanleyDepth_quotient_ge_of_dim_le_two` and
  `PaperLib.MvPolynomial.stanleyDepth_subquotient_ge_of_dim_le_two`: Hall-matching lower bounds
  showing `mvPolyGradedDepth ≤ stanleyDepth` for squarefree monomial quotients `S ⧸ I` and
  subquotients `J / I` (`I ≤ J`, including `J = ⊤`) whose squarefree monomials have support
  cardinality at most `2`.
* `PaperLib.MvPolynomial.connectedSpace_primeSpectrum_quotient_of_isMonomialIdeal`: connectedness of
  `PrimeSpectrum (S ⧸ T)` for proper monomial ideals `T`.
* `PaperLib.MvPolynomial.mvPolyGradedDepth_quotient_eq_ringKrullDim_of_isCohenMacaulay` and
  `PaperLib.MvPolynomial.mvPolyGradedDepth_quotient_eq_of_isCohenMacaulay`: equality
  `(mvPolyGradedDepth K σ (S ⧸ T) : WithBot ℕ∞) = ringKrullDim (S ⧸ T)` (and `= d` when
  `ringKrullDim (S ⧸ T) = d`) for every Cohen–Macaulay proper monomial quotient `S ⧸ T`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, rev. ed., Cambridge Studies in Advanced
  Mathematics 39, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2011,
  `doi:10.1007/978-0-85729-106-6`.
* J. Herzog, M. Vlădoiu, and X. Zheng, "How to compute the Stanley depth of a monomial ideal",
  *J. Algebra* 322 (2009), `doi:10.1016/j.jalgebra.2008.01.006`.
* D. Popescu, "Stanley depth of multigraded modules", *J. Algebra* 321 (2009),
  `doi:10.1016/j.jalgebra.2009.03.009`.
-/

public section

open scoped BigOperators DirectSum Pointwise

open MvPolynomial

universe u v

namespace PaperLib.MvPolynomial

/-! ### 1. Hall-matching Stanley depth lower bound for dimension at most two -/

section DimLeTwoHallBound

private lemma exists_squarefree_mem_sdiff {K : Type u} {σ : Type v} [Field K]
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) (hIJ : I < J) :
    ∃ w : Finset σ, squarefreeMonomial K w ∈ J ∧ squarefreeMonomial K w ∉ I := by
  classical
  obtain ⟨f, hfJ, hfI⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hIJ)
  rw [← hI.isMonomialIdeal.idealOfUpperSet_monomialUpperSet, mem_idealOfUpperSet_iff] at hfI
  rw [← hJ.isMonomialIdeal.idealOfUpperSet_monomialUpperSet, mem_idealOfUpperSet_iff] at hfJ
  push Not at hfI; obtain ⟨γ, hγ, hγI⟩ := hfI
  exact ⟨γ.support, hJ.monomial_one_mem_iff_squarefreeMonomial_mem.mp (hfJ γ hγ),
    mt hI.monomial_one_mem_iff_squarefreeMonomial_mem.mpr (by simpa using hγI)⟩

private noncomputable def subquotientTopEquiv {K : Type u} {σ : Type v} [CommRing K]
    (I : Ideal (MvPolynomial σ K)) :
    (↥((⊤ : Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap
          ((⊤ : Ideal (MvPolynomial σ K)) :
            Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≃ₗ[MvPolynomial σ K]
      (MvPolynomial σ K ⧸ I) :=
  let S := MvPolynomial σ K
  let TSub : Submodule S S := (⊤ : Ideal S)
  let ISub : Submodule S S := I
  let ICom : Submodule S ↥TSub := Submodule.comap TSub.subtype ISub
  let f : (↥TSub ⧸ ICom) →ₗ[S] (S ⧸ ISub) :=
    ICom.liftQ (ISub.mkQ.comp TSub.subtype) fun _ hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mp hx
  let g : (S ⧸ ISub) →ₗ[S] (↥TSub ⧸ ICom) :=
    ISub.liftQ (ICom.mkQ.comp Submodule.topEquiv.symm.toLinearMap) fun _ hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mpr hx
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H p => rfl)
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H y =>
        rcases y with ⟨p, _⟩; rfl)

private lemma mem_quotientMultigradedPiece_subquotientTopEquiv_iff {K : Type u} {σ : Type v}
    [Field K] (I : Ideal (MvPolynomial σ K)) (a : σ →₀ ℤ)
    (q : ↥((⊤ : Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap
          ((⊤ : Ideal (MvPolynomial σ K)) :
            Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    q ∈ quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          ((⊤ : Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap
          ((⊤ : Ideal (MvPolynomial σ K)) :
            Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) a ↔
      subquotientTopEquiv I q ∈
        quotientMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, _⟩, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, hpq⟩
    have hpe : subquotientTopEquiv I (Submodule.Quotient.mk ⟨p, trivial⟩) =
        ((I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).mkQ.restrictScalars K) p := rfl
    exact ⟨⟨p, trivial⟩, hp, (subquotientTopEquiv I).injective (hpe.trans hpq)⟩

/-- If every squarefree monomial in `J \ I` involves at most `d` variables, then the graded
depth of the squarefree monomial subquotient `J / I` is at most `d`. -/
theorem mvPolyGradedDepth_subquotient_le_of_dim_le {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) (hIJ : I < J) (d : ℕ)
    (hdim : ∀ w : Finset σ, squarefreeMonomial K w ∈ J → squarefreeMonomial K w ∉ I →
      w.card ≤ d) :
    mvPolyGradedDepth K σ (↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)) ≤ d := by
  classical
  let instFin : Fintype σ := Fintype.ofFinite σ
  let S := MvPolynomial σ K
  let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  let Ksub := Submodule.comap (J : Submodule S S).subtype (I : Submodule S S)
  let M := ↥(J : Submodule S S) ⧸ Ksub
  let Rₘ := Localization.AtPrime 𝔪; let Mₘ := LocalizedModule 𝔪.primeCompl M
  -- Step 1: Localization Mₘ at 𝔪 is nontrivial
  obtain ⟨w₀, hw₀J, hw₀I⟩ := exists_squarefree_mem_sdiff hI hJ hIJ
  have hMₘ_nt : Nontrivial Mₘ := ⟨⟨LocalizedModule.mk
      (Submodule.Quotient.mk ⟨squarefreeMonomial K w₀, hw₀J⟩) 1, 0, fun heq ↦ by
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (heq.trans (LocalizedModule.zero_mk 1).symm)
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hu
    have hc : (u.1 * squarefreeMonomial K w₀).coeff (finsetExp w₀) = u.1.coeff 0 := by
      simpa [squarefreeMonomial_eq_monomial_finsetExp] using
        coeff_mul_monomial (0 : σ →₀ ℕ) (finsetExp w₀) (1 : K) u.1
    exact hw₀I <| squarefreeMonomial_eq_monomial_finsetExp K w₀ ▸ mem_monomialUpperSet_iff.mp
      ((mem_idealOfUpperSet_iff.mp (hI.isMonomialIdeal.idealOfUpperSet_monomialUpperSet.symm ▸
        Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero Ksub).mp hu))) _
        (Finsupp.mem_support_iff.mpr (hc ▸ mt mem_coordVarIdeal_univ_iff_coeff_zero.mpr u.2)))⟩⟩
  -- Step 2: Every squarefree product of more than d distinct variables annihilates M
  have hann {s : Finset σ} (hs : d < s.card) :
      squarefreeMonomial K s ∈ Module.annihilator S M := Module.mem_annihilator.mpr fun x ↦ by
    induction x using Submodule.Quotient.induction_on with | H g =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change squarefreeMonomial K s * g.1 ∈ I; rw [g.1.as_sum, Finset.mul_sum]
    refine Ideal.sum_mem I fun γ hγ ↦ ?_
    let δ := finsetExp s + γ
    rw [← mul_one (g.1.coeff γ), ← C_mul_monomial, ← mul_assoc, mul_comm _ (C _), mul_assoc,
      show squarefreeMonomial K s * monomial γ (1 : K) = monomial δ 1 by
        rw [squarefreeMonomial_eq_monomial_finsetExp, monomial_mul_monomial, one_mul]]
    refine Ideal.mul_mem_left I _ <| hI.monomial_one_mem_iff_squarefreeMonomial_mem.mpr <|
      by_contra fun hnot ↦ ?_
    have hJδ := hJ.monomial_one_mem_iff_squarefreeMonomial_mem.mp <| monomial_one_mem_of_le
      (le_add_self : γ ≤ δ) (mem_monomialUpperSet_iff.mp ((mem_idealOfUpperSet_iff.mp
        (hJ.isMonomialIdeal.idealOfUpperSet_monomialUpperSet.symm ▸ g.2)) γ hγ))
    have hle : s.card ≤ δ.support.card := Finset.card_le_card fun u hu ↦
      finsetExp_le_iff.mp (le_self_add : finsetExp s ≤ δ) hu
    exact absurd (hdim δ.support hJδ hnot) (by omega)
  -- Step 3: Bound depth by Krull dimension of the support of Mₘ
  rw [mvPolyGradedDepth_eq_localDepth (M := M)]
  refine WithBot.coe_le_coe.mp ((IsLocalRing.depth_le_supportDim (R := Rₘ) (M := Mₘ)).trans ?_)
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator Rₘ Mₘ, ringKrullDim_quotient]
  rcases isEmpty_or_nonempty ↑(PrimeSpectrum.zeroLocus (Module.annihilator Rₘ Mₘ : Set Rₘ)) with
    hemp | _; · rw [Order.krullDim_eq_bot_iff.mpr hemp]; exact bot_le
  rw [Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]; refine iSup_le fun p ↦ ?_
  let f := PrimeSpectrum.comap (algebraMap S Rₘ)
  let U₀ : Set σ := {u | X u ∉ (f (p 0).1).asIdeal}
  have hU₀_le : Nat.card ↥U₀ ≤ d := Nat.card_eq_fintype_card (α := ↥U₀) ▸ by_contra fun hgt ↦ by
    let s : Finset σ := Finset.univ.image (Subtype.val : ↥U₀ → σ)
    have hs_card : d < s.card := by
      rw [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_univ]
      exact lt_of_not_ge hgt
    have hann_le : Module.annihilator S M ≤ (f (p 0).1).asIdeal := fun _ ha ↦ (p 0).2 <|
      Module.mem_annihilator.mpr (LocalizedModule.induction_on fun x _ ↦ by
        rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk,
          Module.mem_annihilator.mp ha x, LocalizedModule.zero_mk])
    have hprod : (∏ u ∈ s, (X u : S)) ∈ (f (p 0).1).asIdeal := by
      simpa [squarefreeMonomial_def] using hann_le (hann hs_card)
    obtain ⟨u, hu_s, hu_p⟩ := (f (p 0).1).isPrime.prod_mem_iff.mp hprod
    obtain ⟨⟨u', hu'⟩, _, rfl⟩ := Finset.mem_image.mp hu_s
    exact hu' hu_p
  let p' : LTSeries ↑(PrimeSpectrum.zeroLocus (coordVarIdeal K U₀ᶜ : Set S)) :=
    RelSeries.mk p.length (fun i ↦ ⟨f (p i).1, by
      rw [PrimeSpectrum.mem_zeroLocus, coordVarIdeal_def, SetLike.coe_subset_coe, Ideal.span_le]
      rintro _ ⟨u, hu, rfl⟩; exact Ideal.comap_mono (p.monotone (Fin.zero_le i)) (not_not.mp hu)⟩)
      fun i ↦ lt_of_le_of_ne (Ideal.comap_mono (p.step i).le) fun heq ↦ (p.step i).ne
        (PrimeSpectrum.localization_comap_injective Rₘ 𝔪.primeCompl (PrimeSpectrum.ext heq))
  have hne : Nonempty ↑(PrimeSpectrum.zeroLocus (coordVarIdeal K U₀ᶜ : Set S)) := ⟨p' 0⟩
  have hkr : ((p.length : ℕ∞) : WithBot ℕ∞) ≤
      Order.krullDim ↑(PrimeSpectrum.zeroLocus (coordVarIdeal K U₀ᶜ : Set S)) :=
    (WithBot.coe_le_coe.mpr (le_iSup (fun q : LTSeries _ ↦ (q.length : ℕ∞)) p')).trans_eq
      Order.krullDim_eq_iSup_length.symm
  rw [← ringKrullDim_quotient, ringKrullDim_quotient_coordVarIdeal_compl K U₀,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add] at hkr
  exact (WithBot.coe_le_coe.mp hkr).trans (Nat.cast_le.mpr hU₀_le)

/-- If every squarefree monomial outside a proper squarefree monomial ideal `I` involves at
most `d` variables, then `mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) ≤ d`. -/
theorem mvPolyGradedDepth_quotient_le_of_dim_le {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) (d : ℕ)
    (hdim : ∀ w : Finset σ, squarefreeMonomial K w ∉ I → w.card ≤ d) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) ≤ d := by
  rw [← mvPolyGradedDepth_congr (subquotientTopEquiv I)]
  exact mvPolyGradedDepth_subquotient_le_of_dim_le hI isSquarefreeMonomialIdeal_top
    (lt_top_iff_ne_top.mpr hI_top) d fun w _ hw ↦ hdim w hw

private lemma hall_condition_of_depth_ge_two_subset {K : Type u} {σ : Type v} [Field K] [Finite σ]
    [DecidableEq σ] {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J)
    (hdim : ∀ w : Finset σ, squarefreeMonomial K w ∈ J → squarefreeMonomial K w ∉ I → w.card ≤ 2)
    (hdepth : 2 ≤ mvPolyGradedDepth K σ (↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
      Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)))
    (V₁ V₀ : Finset σ) (E₂ E₀ : Finset (Finset σ))
    (hV₁ : ∀ v, v ∈ V₁ ↔ squarefreeMonomial K {v} ∈ J ∧ squarefreeMonomial K {v} ∉ I)
    (hE₂ : ∀ e, e ∈ E₂ ↔ squarefreeMonomial K e ∈ J ∧ squarefreeMonomial K e ∉ I ∧ e.card = 2)
    (hV₀ : V₀ ⊆ V₁) (hE₀ : E₀ ⊆ E₂)
    (hcov : ∀ e ∈ E₂, e ∈ E₀ ∨ ∀ x ∈ e, x ∉ V₀)
    (hbase : J ≠ ⊤ ∨ ∃ a : σ, a ∉ V₀ ∧ (X a : MvPolynomial σ K) ∉ I) :
    ∀ s : Finset ↥V₀, s.card ≤ (s.biUnion fun v ↦ E₀.attach.filter fun e ↦ v.1 ∈ e.1).card := by
  classical
  let t : ↥V₀ → Finset ↥E₀ := fun v ↦ E₀.attach.filter fun e ↦ v.1 ∈ e.1
  by_contra! hbad; obtain ⟨s, hs⟩ := hbad; change (s.biUnion t).card < s.card at hs
  let S := MvPolynomial σ K; let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  let Ksub := Submodule.comap (J : Submodule S S).subtype (I : Submodule S S)
  let M := ↥(J : Submodule S S) ⧸ Ksub
  -- Step 1: Extract a nonzero kernel vector c : σ → K supported on s and constant on edges of E₂
  let c_of (f : ↥s → K) (u : σ) : K :=
    if h : ∃ hv : u ∈ V₀, ⟨u, hv⟩ ∈ s then f ⟨⟨u, h.1⟩, h.2⟩ else 0
  have he_pair (e : ↥(s.biUnion t)) : ∃ a b : σ, a ≠ b ∧ e.1.1 = {a, b} :=
    Finset.card_eq_two.mp (hE₂ e.1.1 |>.mp (hE₀ e.1.2)).2.2
  let L : (↥s → K) →ₗ[K] (↥(s.biUnion t) → K) :=
    { toFun := fun f e ↦ c_of f (he_pair e).choose - c_of f (he_pair e).choose_spec.choose
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, c_of]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, c_of]; split_ifs <;> ring }
  have hker_nt : Nontrivial ↥(LinearMap.ker L) := (Module.finrank_pos_iff (R := K)).mp <| by
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    have hrg := (Submodule.finrank_le (LinearMap.range L)).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hsum; omega
  obtain ⟨⟨f₀, hf₀_ker⟩, hf₀_ne⟩ := exists_ne (0 : ↥(LinearMap.ker L))
  let c : σ → K := c_of f₀
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp fun h ↦ hf₀_ne (Subtype.ext h)
  have hc_v₀ : c v₀.1.1 ≠ 0 := by
    simpa [c, c_of, (⟨v₀.1.2, v₀.2⟩ : ∃ hv : v₀.1.1 ∈ V₀, ⟨v₀.1.1, hv⟩ ∈ s)] using hv₀
  have hv₀P := (hV₁ v₀.1.1).mp (hV₀ v₀.1.2)
  have hc_nV₀ {u : σ} (hu : u ∉ V₀) : c u = 0 :=
    dite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd h1 hu
  have hc_V₁ {u : σ} (hcu : c u ≠ 0) : u ∈ V₁ := by
    dsimp only [c, c_of] at hcu; split_ifs at hcu with h; exacts [hV₀ h.1, absurd rfl hcu]
  have hc_edge (e) (heE : e ∈ E₂) {x y} (hx : x ∈ e) (hy : y ∈ e) : c x = c y := by
    rcases hcov e heE with heE₀ | hnone
    · by_cases hex : ∃ v : ↥V₀, v ∈ s ∧ v.1 ∈ e
      · obtain ⟨v, hvs, hve⟩ := hex
        let e' : ↥(s.biUnion t) := ⟨⟨e, heE₀⟩, Finset.mem_biUnion.mpr
          ⟨v, hvs, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hve⟩⟩⟩
        have hsub := sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hf₀_ker) e')
        change x ∈ e'.1.1 at hx; change y ∈ e'.1.1 at hy
        rw [(he_pair e').choose_spec.choose_spec.2] at hx hy; dsimp only [c]
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        exacts [rfl, (Finset.mem_singleton.mp hy) ▸ hsub, (Finset.mem_singleton.mp hx) ▸ hsub.symm,
          by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]]
      · have hc0 {z} (hz : z ∈ e) : c z = 0 :=
          dite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd ⟨⟨z, h1⟩, h2, hz⟩ hex
        rw [hc0 hx, hc0 hy]
    · rw [hc_nV₀ (hnone x hx), hc_nV₀ (hnone y hy)]
  -- Step 2: Build the S-linear map φ : ↥𝔪 →ₗ[S] M weighted by c
  let mkM : ∀ {p : S}, p ∈ J → M := fun hp ↦ Submodule.Quotient.mk ⟨_, hp⟩
  let term (γ : σ →₀ ℕ) (a : K) : M := if h : γ.support.Nonempty then
    if hm : monomial γ (1 : K) ∈ J then (C (a * c h.choose) : S) • mkM hm else 0 else 0
  have hterm_eq {γ} (h : γ.support.Nonempty) (hm : monomial γ (1 : K) ∈ J) (a : K) :
      term γ a = (C (a * c h.choose) : S) • mkM hm := by dsimp only [term]; split_ifs; rfl
  have hterm_notJ {γ} (hm : monomial γ (1 : K) ∉ J) (a : K) : term γ a = 0 := by
    dsimp only [term]; split_ifs <;> simp_all
  have hterm_zero (γ) : term γ 0 = 0 := by dsimp only [term]; split_ifs <;> simp
  let φ_raw : S →+ M :=
    { toFun := fun p ↦ p.coeff.sum term, map_zero' := by simp
      map_add' := fun p q ↦ AddMonoidAlgebra.coeff_add p q ▸ Finsupp.sum_add_index' hterm_zero
        fun _ _ _ ↦ by dsimp only [term]; split_ifs <;> simp [add_mul, map_add, add_smul] }
  have hφ_mon (γ : σ →₀ ℕ) (a : K) : φ_raw (monomial γ a) = term γ a := by
    change (monomial γ a).coeff.sum term = term γ a
    rw [show (monomial γ a).coeff = Finsupp.single γ a from Finsupp.ext fun _ ↦ by
      simp [coeff_monomial, Finsupp.single_apply], Finsupp.sum_single_index (hterm_zero γ)]
  have hterm_X (u : σ) (γ : σ →₀ ℕ) (a : K) (hγ : γ.support.Nonempty) :
      term (Finsupp.single u 1 + γ) a = (X u : S) • term γ a := by
    let δ := Finsupp.single u 1 + γ; have hsub := Finsupp.support_mono (le_add_self : γ ≤ δ)
    have hδ := hγ.mono hsub
    have hδ_eq : monomial δ (1 : K) = X u * monomial γ 1 := by simp [δ, X, monomial_mul_monomial]
    by_cases hmδ : monomial δ (1 : K) ∈ J; swap
    · rw [hterm_notJ hmδ, hterm_notJ fun hm ↦ hmδ (hδ_eq ▸ J.mul_mem_left _ hm), smul_zero]
    have hLHS : term δ a = (C (a * c hγ.choose) : S) • mkM hmδ := by
      rw [hterm_eq hδ hmδ]; by_cases hmI : monomial δ (1 : K) ∈ I
      · have h0 : mkM hmδ = 0 := (Submodule.Quotient.mk_eq_zero Ksub).mpr hmI
        rw [h0, smul_zero, smul_zero]
      · have hsf := hJ.monomial_one_mem_iff_squarefreeMonomial_mem.mp hmδ
        have hnI := mt hI.monomial_one_mem_iff_squarefreeMonomial_mem.mpr hmI
        rcases Nat.lt_or_eq_of_le (hdim δ.support hsf hnI) with hlt | heq
        · rw [Finset.card_le_one.mp (Nat.lt_succ_iff.mp hlt) _ hδ.choose_spec _
            (hsub hγ.choose_spec)]
        · rw [hc_edge δ.support ((hE₂ _).mpr ⟨hsf, hnI, heq⟩) hδ.choose_spec
            (hsub hγ.choose_spec)]
    change term δ a = _; rw [hLHS]; by_cases hmγ : monomial γ (1 : K) ∈ J
    · rw [hterm_eq hγ hmγ, ← mul_smul, mul_comm (X u : S), mul_smul,
        (Submodule.Quotient.mk_smul Ksub (X u : S) ⟨monomial γ 1, hmγ⟩).symm]
      exact congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext (by simp [hδ_eq])))
    · have hc0 : c hγ.choose = 0 := by_contra fun hne ↦ hmγ <| monomial_one_mem_of_le
        (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hγ.choose_spec)))
        (by simpa [X, squarefreeMonomial_singleton] using ((hV₁ _).mp (hc_V₁ hne)).1)
      rw [hterm_notJ hmγ, hc0, mul_zero, map_zero, zero_smul, smul_zero]
  have hφ_smul : ∀ (r p : S), p ∈ 𝔪 → φ_raw (r * p) = r • φ_raw p := fun r ↦ by
    induction r using _root_.MvPolynomial.induction_on with
    | C k =>
      intro p _; nth_rw 1 [p.as_sum]; rw [Finset.mul_sum, map_sum,
        show φ_raw p = p.coeff.sum term from rfl, _root_.MvPolynomial.sum_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [C_mul_monomial, hφ_mon]; dsimp only [term]; split_ifs <;> simp [map_mul, mul_smul]
    | add _ _ ih₁ ih₂ => intro p hp; simp [add_mul, ih₁ p hp, ih₂ p hp, add_smul]
    | mul_X r u ih =>
      intro p hp; rw [mul_assoc, ih (X u * p) (𝔪.mul_mem_left _ hp), mul_smul]; congr 1
      nth_rw 1 [p.as_sum]; rw [Finset.mul_sum, map_sum,
        show φ_raw p = p.coeff.sum term from rfl, _root_.MvPolynomial.sum_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hp0 : γ.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
        Finsupp.mem_support_iff.mp (h0 ▸ hγ) (mem_coordVarIdeal_univ_iff_coeff_zero.mp hp)
      rw [show X u * monomial γ (p.coeff γ) = monomial (Finsupp.single u 1 + γ) (p.coeff γ) by
        simp [X, monomial_mul_monomial], hφ_mon, hterm_X u γ _ hp0]
  let φ : ↥𝔪 →ₗ[S] M :=
    ⟨⟨fun p ↦ φ_raw p.1, fun p q ↦ map_add φ_raw p.1 q.1⟩, fun r p ↦ hφ_smul r p.1 p.2⟩
  -- Step 3: Extend φ to ψ : S →ₗ[S] M via Ext¹ vanishing from 2 ≤ depth
  obtain ⟨ψ, hψ⟩ := (ModuleCat.ext_quotient_one_subsingleton_iff (ModuleCat.of S M) 𝔪).mp
    (ModuleCat.subsingleton_ext_of_lt_depth (show (1 : ℕ∞) < 𝔪.depth (ModuleCat.of S M) by
      rw [← mvPolyGradedDepth_def]; exact lt_of_lt_of_le (by norm_num) hdepth)) φ
  -- Step 4: Evaluate ψ at X v₀.1.1 to contradict X v₀.1.1 ∉ I
  obtain ⟨⟨g, hgJ⟩, hg⟩ := Quotient.exists_rep (ψ 1)
  have hmem_m (u : σ) : (X u : S) ∈ 𝔪 := by
    rw [show 𝔪 = Ideal.span _ from coordVarIdeal_def K Set.univ]
    exact Ideal.subset_span ⟨u, trivial, rfl⟩
  have hg0 : g.coeff 0 = 0 := by
    rcases hbase with hJ_top | ⟨a, haV₀, haI⟩
    · exact mem_coordVarIdeal_univ_iff_coeff_zero.mp
        (hJ.isMonomialIdeal.le_coordVarIdeal_univ_iff_ne_top.mpr hJ_top hgJ)
    · have hne_a : (Finsupp.single a 1 : σ →₀ ℕ).support.Nonempty := ⟨a, by simp⟩
      have hch_a : hne_a.choose = a := Finset.mem_singleton.mp (by simpa using hne_a.choose_spec)
      have hφ_a : φ ⟨X a, hmem_m a⟩ = 0 := by
        change φ_raw (monomial (Finsupp.single a 1) 1) = 0; rw [hφ_mon]
        by_cases hm_a : monomial (Finsupp.single a 1) (1 : K) ∈ J
        · rw [hterm_eq hne_a hm_a 1, hch_a, hc_nV₀ haV₀, mul_zero, map_zero, zero_smul]
        · exact hterm_notJ hm_a 1
      have hLHS_a : ψ (X a) = mkM (J.mul_mem_left (X a) hgJ) := by
        conv_lhs => rw [← mul_one (X a), ← smul_eq_mul, map_smul, ← hg]
        exact (Submodule.Quotient.mk_smul Ksub (X a) ⟨g, hgJ⟩).symm
      have hXa_g : X a * g ∈ I := (Submodule.Quotient.mk_eq_zero Ksub).mp <|
        hLHS_a.symm.trans ((hψ (X a) (hmem_m a)).trans hφ_a)
      by_contra hgc0
      have hXc : (X a * g).coeff (Finsupp.single a 1) = g.coeff 0 := by
        simpa using coeff_X_mul (0 : σ →₀ ℕ) a g
      have hsp : Finsupp.single a 1 ∈ (X a * g).support := Finsupp.mem_support_iff.mpr (hXc ▸ hgc0)
      exact haI <| by
        simpa [X] using hI.isMonomialIdeal.mem_iff.mp hXa_g (Finsupp.single a 1) hsp
  have hv₀J : X v₀.1.1 ∈ J := by simpa [squarefreeMonomial_singleton] using hv₀P.1
  have hdiff : X v₀.1.1 * g - C (c v₀.1.1) * X v₀.1.1 ∈ I := (Submodule.Quotient.eq Ksub).mp <| by
    have hm : monomial (Finsupp.single v₀.1.1 1) (1 : K) ∈ J := by simpa [X] using hv₀J
    have hne : (Finsupp.single v₀.1.1 1 : σ →₀ ℕ).support.Nonempty := ⟨v₀.1.1, by simp⟩
    have hch : hne.choose = v₀.1.1 := Finset.mem_singleton.mp (by simpa using hne.choose_spec)
    have hLHS : ψ (X v₀.1.1) = mkM (J.mul_mem_left (X v₀.1.1) hgJ) := by
      conv_lhs => rw [← mul_one (X v₀.1.1), ← smul_eq_mul, map_smul, ← hg]
      exact (Submodule.Quotient.mk_smul Ksub (X v₀.1.1) ⟨g, hgJ⟩).symm
    have hRHS : φ ⟨X v₀.1.1, hmem_m v₀.1.1⟩ = mkM (J.mul_mem_left (C (c v₀.1.1)) hv₀J) := by
      change φ_raw (monomial (Finsupp.single v₀.1.1 1) 1) = _
      rw [hφ_mon, hterm_eq hne hm 1, hch, one_mul,
        ← Submodule.Quotient.mk_smul Ksub (C (c v₀.1.1)) ⟨_, hm⟩]; congr 1
    exact hLHS.symm.trans ((hψ (X v₀.1.1) (hmem_m v₀.1.1)).trans hRHS)
  have hcoeff_ne :
      (X v₀.1.1 * g - C (c v₀.1.1) * X v₀.1.1).coeff (Finsupp.single v₀.1.1 1) ≠ 0 := by
    have hX0 : (X v₀.1.1 * g).coeff (Finsupp.single v₀.1.1 1) = 0 := by
      simpa [hg0] using coeff_X_mul (0 : σ →₀ ℕ) v₀.1.1 g
    rw [coeff_sub, hX0, coeff_C_mul, coeff_X]; simpa using hc_v₀
  rw [← hI.isMonomialIdeal.idealOfUpperSet_monomialUpperSet, mem_idealOfUpperSet_iff] at hdiff
  exact hv₀P.2 (by simpa [squarefreeMonomial_singleton, X] using
    mem_monomialUpperSet_iff.mp (hdiff _ (Finsupp.mem_support_iff.mpr hcoeff_ne)))

/-- Stanley's inequality for squarefree monomial quotients `S ⧸ I` of Krull dimension at most
two: if every squarefree monomial outside `I` involves at most two variables, then
`mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) ≤ stanleyDepth (S ⧸ I)`. -/
theorem stanleyDepth_quotient_ge_of_dim_le_two {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hdim : ∀ w : Finset σ, squarefreeMonomial K w ∉ I → w.card ≤ 2) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  by_cases hI_top : I = ⊤
  · subst hI_top
    rw [mvPolyGradedDepth_of_subsingleton, stanleyDepth_of_subsingleton]
  let instFin : Fintype σ := Fintype.ofFinite σ
  let S := MvPolynomial σ K
  let P : Set (Finset σ) := {w | squarefreeMonomial K w ∉ I}
  have hnot_mem_of_subset {w u : Finset σ} (hwu : w ⊆ u) (hu : u ∈ P) : w ∈ P :=
    fun hw ↦ hu (Ideal.mem_of_dvd I (squarefreeMonomial_dvd_of_subset K hwu) hw)
  have h1_notI : (1 : S) ∉ I := fun h1 ↦ hI_top ((Ideal.eq_top_iff_one I).mpr h1)
  have hP_empty : (∅ : Finset σ) ∈ P := by simpa [P, squarefreeMonomial_empty] using h1_notI
  have hd_le := mvPolyGradedDepth_quotient_le_of_dim_le hI hI_top 2 hdim
  cases hd : mvPolyGradedDepth K σ (S ⧸ I) with
  | top => rw [hd] at hd_le; exact absurd hd_le (by simp)
  | coe d =>
    have hdl : d ≤ 2 := Nat.cast_le.mp (by rw [← hd]; exact hd_le)
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · exact zero_le
    · have hex : ∃ v₀ : σ, (X v₀ : S) ∉ I := by
        by_contra! hall
        have hle_univ : coordVarIdeal K (Set.univ : Set σ) ≤ I := by
          rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, _, rfl⟩; exact hall v
        have heq_univ : I = coordVarIdeal K (Set.univ : Set σ) :=
          le_antisymm (hI.isMonomialIdeal.le_coordVarIdeal_univ_iff_ne_top.mpr hI_top) hle_univ
        rw [heq_univ, mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero] at hd
        exact absurd hd (by simp)
      obtain ⟨v₀, hv₀_nI⟩ := hex
      have hv₀_P : ({v₀} : Finset σ) ∈ P := by
        simpa [P, squarefreeMonomial_singleton] using hv₀_nI
      let P' : Finset (Finset σ) := (Finset.univ.filter fun w : Finset σ ↦ w ∈ P) \ {∅, {v₀}}
      let e := Fintype.equivFin (Option ↥P')
      let u : Fin (Fintype.card (Option ↥P')) → Finset σ :=
        fun i ↦ (e.symm i).elim ∅ (·.1)
      let v : Fin (Fintype.card (Option ↥P')) → Finset σ :=
        fun i ↦ (e.symm i).elim {v₀} (·.1)
      have hP_part : IsIntervalPartition P u v := ⟨fun i ↦ by
        rcases hki : e.symm i with _ | a <;>
          simp only [u, v, Option.elim_none, Option.elim_some, hki]
        · exact ⟨Finset.empty_subset _, fun _ _ h2 ↦ hnot_mem_of_subset h2 hv₀_P⟩
        · exact ⟨le_rfl, fun _ h1 h2 ↦
            (le_antisymm h2 h1) ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp a.2).1).2⟩,
        fun w hw ↦ by
          by_cases hw0 : w = ∅ ∨ w = {v₀}
          · refine ⟨e none, ⟨?_, ?_⟩, fun j ⟨hj1, hj2⟩ ↦ e.symm.injective ?_⟩
            · simp [u]
            · rcases hw0 with rfl | rfl <;> simp [v]
            · rcases hkj : e.symm j with _ | a
              · rw [e.symm_apply_apply]
              · simp only [u, v, Option.elim_some, hkj] at hj1 hj2
                have hwa : w = a.1 := le_antisymm hj2 hj1
                have ha_mem := (Finset.mem_sdiff.mp a.2).2
                rw [← hwa] at ha_mem
                exact absurd (by rcases hw0 with rfl | rfl <;> simp) ha_mem
          · have hwP' : w ∈ P' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, by simpa using hw0⟩
            refine ⟨e (some ⟨w, hwP'⟩), ⟨by simp [u], by simp [v]⟩,
              fun j ⟨hj1, hj2⟩ ↦ e.symm.injective ?_⟩
            rcases hkj : e.symm j with _ | a <;>
              simp only [u, v, Option.elim_none, Option.elim_some, hkj] at hj1 hj2
            · exfalso; exact hw0 (Finset.subset_singleton_iff.mp hj2)
            · rw [e.symm_apply_apply]
              exact congrArg some (Subtype.ext (le_antisymm hj2 hj1).symm)⟩
      refine (le_iInf fun i ↦ Nat.cast_le.mpr ?_).trans (hP_part.le_stanleyDepth_quotient hI)
      rcases hki : e.symm i with _ | a <;>
        simp only [v, Option.elim_none, Option.elim_some, hki]
      · simp
      · refine Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun ha ↦ ?_)
        have ha_mem := (Finset.mem_sdiff.mp a.2).2
        simp [ha] at ha_mem
    · let V₁ := Finset.univ.filter fun v ↦ ({v} : Finset σ) ∈ P
      let E₂ := Finset.univ.filter fun e : Finset σ ↦ e ∈ P ∧ e.card = 2
      have hV₁ (v) : v ∈ V₁ ↔
          squarefreeMonomial K {v} ∈ (⊤ : Ideal S) ∧ squarefreeMonomial K {v} ∉ I := by
        simp [V₁, P]
      have hE₂ (e) : e ∈ E₂ ↔
          squarefreeMonomial K e ∈ (⊤ : Ideal S) ∧ squarefreeMonomial K e ∉ I ∧ e.card = 2 := by
        simp [E₂, P]
      have hE₂_ne : E₂.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle1 : ∀ w : Finset σ, squarefreeMonomial K w ∉ I → w.card ≤ 1 := fun w hw ↦ by
          by_contra! hgt
          have hw2 : w.card = 2 := Nat.le_antisymm (hdim w hw) hgt
          have hwE₂ : w ∈ E₂ := (hE₂ w).mpr ⟨Submodule.mem_top, hw, hw2⟩
          simp [hemp] at hwE₂
        have h1 := mvPolyGradedDepth_quotient_le_of_dim_le hI hI_top 1 hle1
        rw [hd] at h1; exact absurd h1 (by norm_num)
      obtain ⟨e₀, he₀⟩ := hE₂_ne
      obtain ⟨_, he₀_nI, he₀_card⟩ := (hE₂ e₀).mp he₀
      obtain ⟨a, b, hab, he₀_eq⟩ := Finset.card_eq_two.mp he₀_card
      have ha_e₀ : a ∈ e₀ := by simp [he₀_eq]
      have ha_nI : (X a : S) ∉ I := by
        rw [← squarefreeMonomial_singleton K a]
        exact hnot_mem_of_subset (Finset.singleton_subset_iff.mpr ha_e₀) he₀_nI
      let V₀ := V₁ \ {a, b}
      let E₀ := E₂ \ {e₀}
      have hcov : ∀ e ∈ E₂, e ∈ E₀ ∨ ∀ x ∈ e, x ∉ V₀ := fun e heE ↦ by
        by_cases he : e = e₀
        · right; intro x hx hxV₀; subst he
          rw [he₀_eq] at hx; exact (Finset.mem_sdiff.mp hxV₀).2 hx
        · left; exact Finset.mem_sdiff.mpr ⟨heE, Finset.mem_singleton.not.mpr he⟩
      have hdepth_top : 2 ≤ mvPolyGradedDepth K σ
          (↥((⊤ : Ideal S) : Submodule S S) ⧸
            Submodule.comap ((⊤ : Ideal S) : Submodule S S).subtype (I : Submodule S S)) := by
        rw [mvPolyGradedDepth_congr (subquotientTopEquiv I), hd]; exact le_rfl
      have hhall := hall_condition_of_depth_ge_two_subset (K := K) (σ := σ) (I := I)
        (J := (⊤ : Ideal S)) hI (isSquarefreeMonomialIdeal_top (R := K) (ι := σ))
        (fun w _ hw ↦ hdim w hw) hdepth_top V₁ V₀ E₂ E₀ hV₁ hE₂ Finset.sdiff_subset
        Finset.sdiff_subset hcov
        (Or.inr ⟨a, fun ha ↦ (Finset.mem_sdiff.mp ha).2 (by simp), ha_nI⟩)
      obtain ⟨f, hf_inj, hf_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hhall
      let U : Finset (Finset σ) := E₀ \ Finset.univ.image fun v ↦ (f v).1
      let e := Fintype.equivFin (Unit ⊕ (↥V₀ ⊕ ↥U))
      let u : Fin (Fintype.card (Unit ⊕ (↥V₀ ⊕ ↥U))) → Finset σ :=
        fun i ↦ (e.symm i).elim (fun _ ↦ ∅) (Sum.elim (fun v ↦ {v.1}) (·.1))
      let v : Fin (Fintype.card (Unit ⊕ (↥V₀ ⊕ ↥U))) → Finset σ :=
        fun i ↦ (e.symm i).elim (fun _ ↦ e₀) (Sum.elim (fun v ↦ (f v).1) (·.1))
      have hf_in (x : ↥V₀) : x.1 ∈ (f x).1 := (Finset.mem_filter.mp (hf_mem x)).2
      have hE₀_mem (w : ↥E₀) : w.1 ∈ P ∧ w.1.card = 2 :=
        ⟨((hE₂ w.1).mp (Finset.mem_sdiff.mp w.2).1).2.1,
          ((hE₂ w.1).mp (Finset.mem_sdiff.mp w.2).1).2.2⟩
      have hfa {x : ↥V₀} {w} (h1 : {x.1} ⊆ w) (h2 : w ⊆ (f x).1) :
          w = {x.1} ∨ w = (f x).1 := by
        have hw1 := Finset.card_le_card h1; have hw2 := Finset.card_le_card h2
        rw [Finset.card_singleton] at hw1; rw [(hE₀_mem (f x)).2] at hw2
        rcases (by omega : w.card = 1 ∨ w.card = 2) with hc | hc
        exacts [Or.inl (Finset.eq_of_subset_of_card_le h1 (by simp [hc])).symm,
          Or.inr (Finset.eq_of_subset_of_card_le h2 (by rw [(hE₀_mem (f x)).2, hc]))]
      have hnoU {x : ↥V₀} {y : ↥U} {w} (hwa : w ⊆ (f x).1) (hbw : y.1 ⊆ w) (hwb : w ⊆ y.1) :
          False := (Finset.mem_sdiff.mp y.2).2 <| Finset.mem_image.mpr ⟨x, Finset.mem_univ _,
        (Finset.eq_of_subset_of_card_le hwa (by
          rw [(hE₀_mem (f x)).2, ← (hE₀_mem ⟨y.1, Finset.sdiff_subset y.2⟩).2]
          exact Finset.card_le_card hbw)).symm.trans (le_antisymm hwb hbw)⟩
      have huniq {i j w} (hi1 : u i ⊆ w) (hi2 : w ⊆ v i) (hj1 : u j ⊆ w) (hj2 : w ⊆ v j) :
          i = j := e.symm.injective <| by
        rcases hki : e.symm i with _ | (x | y) <;> rcases hkj : e.symm j with _ | (x' | y') <;>
          simp only [u, v, Sum.elim_inl, Sum.elim_inr, hki, hkj] at hi1 hi2 hj1 hj2
        · rfl
        · exfalso; exact (Finset.mem_sdiff.mp x'.2).2 <|
            by simpa [← he₀_eq] using hj1.trans hi2 (Finset.mem_singleton_self x'.1)
        · exfalso
          have heq := Finset.eq_of_subset_of_card_le (hj1.trans hi2)
            (by rw [he₀_card, (hE₀_mem ⟨y'.1, Finset.sdiff_subset y'.2⟩).2])
          exact (Finset.mem_sdiff.mp (Finset.sdiff_subset y'.2)).2 (by simp [heq])
        · exfalso; exact (Finset.mem_sdiff.mp x.2).2 <|
            by simpa [← he₀_eq] using hi1.trans hj2 (Finset.mem_singleton_self x.1)
        · rcases hfa hi1 hi2 with rfl | rfl <;> rcases hfa hj1 hj2 with h | h
          exacts [congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Finset.singleton_injective h)),
            absurd (congrArg Finset.card h) (by simp [(hE₀_mem (f x')).2]),
            absurd (congrArg Finset.card h) (by simp [(hE₀_mem (f x)).2]),
            congrArg (Sum.inr ∘ Sum.inl) (hf_inj (Subtype.ext h))]
        · exact False.elim (hnoU hi2 hj1 hj2)
        · exfalso
          have heq := Finset.eq_of_subset_of_card_le (hi1.trans hj2)
            (by rw [he₀_card, (hE₀_mem ⟨y.1, Finset.sdiff_subset y.2⟩).2])
          exact (Finset.mem_sdiff.mp (Finset.sdiff_subset y.2)).2 (by simp [heq])
        · exact False.elim (hnoU hj2 hi1 hi2)
        · exact congrArg (Sum.inr ∘ Sum.inr)
            (Subtype.ext ((le_antisymm hi2 hi1).symm.trans (le_antisymm hj2 hj1)))
      have hP_part : IsIntervalPartition P u v := ⟨fun i ↦ by
        rcases hki : e.symm i with _ | (x | y) <;>
          simp only [u, v, Sum.elim_inl, Sum.elim_inr, hki]
        · exact ⟨Finset.empty_subset _, fun _ _ h2 ↦ hnot_mem_of_subset h2 he₀_nI⟩
        · exact ⟨Finset.singleton_subset_iff.mpr (hf_in x), fun _ h1 h2 ↦
            (hfa h1 h2).elim (· ▸ (hV₁ x.1).mp (Finset.mem_sdiff.mp x.2).1 |>.2)
              (· ▸ (hE₀_mem (f x)).1)⟩
        · exact ⟨le_rfl, fun _ h1 h2 ↦
            (le_antisymm h2 h1) ▸ (hE₀_mem ⟨y.1, Finset.sdiff_subset y.2⟩).1⟩,
        fun w hw ↦ by
          have hmk (i) (hi : u i ⊆ w) (hv : w ⊆ v i) : ∃! j, u j ⊆ w ∧ w ⊆ v j :=
            ⟨i, ⟨hi, hv⟩, fun j ⟨hj1, hj2⟩ ↦ huniq hj1 hj2 hi hv⟩
          have hw2 : w.card ≤ 2 := hdim w hw
          rcases (by omega : w.card = 0 ∨ w.card = 1 ∨ w.card = 2) with hc0 | hc1 | hc2
          · exact hmk (e (Sum.inl ())) (by simp [u])
              (by rw [Finset.card_eq_zero.mp hc0]; simp [v])
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
            by_cases hxe₀ : x ∈ e₀
            · exact hmk (e (Sum.inl ())) (by simp [u]) (by simpa [v] using hxe₀)
            · have hxV₀ : x ∈ V₀ := Finset.mem_sdiff.mpr
                ⟨(hV₁ x).mpr ⟨Submodule.mem_top, hw⟩, by simpa [← he₀_eq] using hxe₀⟩
              exact hmk (e (Sum.inr (Sum.inl ⟨x, hxV₀⟩))) (by simp [u])
                (by simpa [v] using hf_in ⟨x, hxV₀⟩)
          · by_cases hwe₀ : w = e₀
            · subst hwe₀; exact hmk (e (Sum.inl ())) (by simp [u]) (by simp [v])
            · have hwE₀ : w ∈ E₀ := Finset.mem_sdiff.mpr
                ⟨(hE₂ w).mpr ⟨Submodule.mem_top, hw, hc2⟩, Finset.mem_singleton.not.mpr hwe₀⟩
              by_cases him : ∃ x : ↥V₀, (f x).1 = w
              · obtain ⟨x, hx⟩ := him; exact hmk (e (Sum.inr (Sum.inl x)))
                  (by simpa [u, ← hx] using hf_in x) (by simpa [v] using hx.symm.le)
              · exact hmk (e (Sum.inr (Sum.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwE₀,
                  fun hm ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hm; him ⟨x, hx⟩⟩⟩)))
                  (by simp [u]) (by simp [v])⟩
      refine (le_iInf fun i ↦ Nat.cast_le.mpr ?_).trans (hP_part.le_stanleyDepth_quotient hI)
      rcases hki : e.symm i with _ | (x | y) <;>
        simp only [v, Sum.elim_inl, Sum.elim_inr, hki]
      exacts [he₀_card.ge, (hE₀_mem (f x)).2.ge,
        (hE₀_mem ⟨y.1, Finset.sdiff_subset y.2⟩).2.ge]

/-- Stanley's inequality for squarefree monomial subquotients `J / I` of dimension at most two:
if `I ≤ J` are squarefree monomial ideals and every squarefree monomial in `J \ I` involves at
most two variables, then `mvPolyGradedDepth K σ (J ⧸ I.comap J.subtype) ≤ stanleyDepth (J / I)`.
In particular, taking `J = ⊤` yields the quotient case `S ⧸ I`. -/
theorem stanleyDepth_subquotient_ge_of_dim_le_two {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) (hIJ : I ≤ J)
    (hdim : ∀ w : Finset σ, squarefreeMonomial K w ∈ J → squarefreeMonomial K w ∉ I →
      w.card ≤ 2) :
    mvPolyGradedDepth K σ (↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)) ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ) (J : Submodule _ _))
        (Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _))) := by
  classical
  by_cases hI_eq_J : I = J
  · subst hI_eq_J
    have hcom : Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) = ⊤ := by
      ext ⟨x, hx⟩; simp
    have : Subsingleton (↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (I : Submodule _ _).subtype (I : Submodule _ _)) :=
      Submodule.Quotient.subsingleton_iff.mpr hcom
    rw [mvPolyGradedDepth_of_subsingleton, stanleyDepth_of_subsingleton]
  have hIJ_lt : I < J := lt_of_le_of_ne hIJ hI_eq_J
  by_cases hJ_top : J = ⊤
  · subst hJ_top
    rw [mvPolyGradedDepth_congr (subquotientTopEquiv I),
      stanleyDepth_congr (subquotientTopEquiv I)
        (mem_quotientMultigradedPiece_subquotientTopEquiv_iff I)]
    exact stanleyDepth_quotient_ge_of_dim_le_two hI fun w hw ↦ hdim w Submodule.mem_top hw
  let instFin : Fintype σ := Fintype.ofFinite σ
  let M := ↥(J : Submodule (MvPolynomial σ K) _) ⧸
    Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)
  let P : Set (Finset σ) := {w | squarefreeMonomial K w ∈ J ∧ squarefreeMonomial K w ∉ I}
  have hP_card {w} (hw : w ∈ P) : 1 ≤ w.card ∧ w.card ≤ 2 :=
    ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun he ↦ hJ_top <|
      (Ideal.eq_top_iff_one J).mpr (squarefreeMonomial_empty K ▸ he ▸ hw.1)), hdim w hw.1 hw.2⟩
  -- Step 1: Graded depth of J / I is at most 2
  have hd_le := mvPolyGradedDepth_subquotient_le_of_dim_le hI hJ hIJ_lt 2 hdim
  cases hd : mvPolyGradedDepth K σ M with
  | top => rw [hd] at hd_le; exact absurd hd_le (by simp)
  | coe d =>
    have hdl : d ≤ 2 := Nat.cast_le.mp (by rw [← hd]; exact hd_le)
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    -- Step 2: Depth 0 is trivial, and depth 1 uses a singleton interval partition
    · exact zero_le
    · obtain ⟨_, u, hP⟩ := exists_isIntervalPartition_singleton
        (Set.Finite.subset Set.finite_univ (Set.subset_univ P))
      exact (le_iInf fun i ↦ Nat.cast_le.mpr (hP_card ((hP.1 i).2 (u i) le_rfl le_rfl)).1).trans
        (hP.le_stanleyDepth_monomialSubquotient hI hJ)
    -- Step 3: Depth 2 constructs an interval partition from a Hall matching V₁ → E₂
    · let V₁ := Finset.univ.filter fun v ↦ {v} ∈ P
      let E₂ := Finset.univ.filter fun e : Finset σ ↦ e ∈ P ∧ e.card = 2
      have hV₁ (v) : v ∈ V₁ ↔ squarefreeMonomial K {v} ∈ J ∧ squarefreeMonomial K {v} ∉ I :=
        by simp [V₁, P]
      have hE₂ (e) : e ∈ E₂ ↔ squarefreeMonomial K e ∈ J ∧ squarefreeMonomial K e ∉ I ∧
        e.card = 2 := by simp [E₂, P, and_assoc]
      obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun v : ↥V₁ ↦ E₂.attach.filter fun e ↦ v.1 ∈ e.1)).mp
        (hall_condition_of_depth_ge_two_subset hI hJ hdim (hd ▸ le_rfl) V₁ V₁ E₂ E₂
          hV₁ hE₂ (Finset.Subset.refl _) (Finset.Subset.refl _) (fun _ he ↦ Or.inl he)
          (Or.inl hJ_top))
      let U : Finset (Finset σ) := E₂ \ Finset.univ.image fun v ↦ (f v).1
      let e := Fintype.equivFin (↥V₁ ⊕ ↥U)
      let u : Fin (Fintype.card (↥V₁ ⊕ ↥U)) → Finset σ :=
        fun i ↦ (e.symm i).elim (fun a ↦ {a.1}) (·.1)
      let v : Fin (Fintype.card (↥V₁ ⊕ ↥U)) → Finset σ :=
        fun i ↦ (e.symm i).elim (fun a ↦ (f a).1) (·.1)
      have hf_in (a : ↥V₁) : a.1 ∈ (f a).1 := (Finset.mem_filter.mp (hf_mem a)).2
      have hE₂_mem (w : ↥E₂) : w.1 ∈ P ∧ w.1.card = 2 :=
        ⟨⟨((hE₂ w.1).mp w.2).1, ((hE₂ w.1).mp w.2).2.1⟩, ((hE₂ w.1).mp w.2).2.2⟩
      have hfa {a : ↥V₁} {w} (h1 : {a.1} ⊆ w) (h2 : w ⊆ (f a).1) : w = {a.1} ∨ w = (f a).1 := by
        have hw1 := Finset.card_le_card h1; have hw2 := Finset.card_le_card h2
        rw [Finset.card_singleton] at hw1; rw [(hE₂_mem (f a)).2] at hw2
        rcases (by omega : w.card = 1 ∨ w.card = 2) with hc | hc
        exacts [Or.inl (Finset.eq_of_subset_of_card_le h1 (by simp [hc])).symm,
          Or.inr (Finset.eq_of_subset_of_card_le h2 (by rw [(hE₂_mem (f a)).2, hc]))]
      have hnoU {a : ↥V₁} {b : ↥U} {w} (hwa : w ⊆ (f a).1) (hbw : b.1 ⊆ w) (hwb : w ⊆ b.1) :
          False := (Finset.mem_sdiff.mp b.2).2 <| Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
        (Finset.eq_of_subset_of_card_le hwa (by
          rw [(hE₂_mem (f a)).2, ← (hE₂_mem ⟨b.1, Finset.sdiff_subset b.2⟩).2]
          exact Finset.card_le_card hbw)).symm.trans (le_antisymm hwb hbw)⟩
      have huniq {i j w} (hi1 : u i ⊆ w) (hi2 : w ⊆ v i) (hj1 : u j ⊆ w) (hj2 : w ⊆ v j) :
          i = j := e.symm.injective <| by
        rcases hki : e.symm i with a | a <;> rcases hkj : e.symm j with b | b <;>
          simp only [u, v, Sum.elim_inl, Sum.elim_inr, hki, hkj] at hi1 hi2 hj1 hj2
        · rcases hfa hi1 hi2 with rfl | rfl <;> rcases hfa hj1 hj2 with h | h
          exacts [congrArg Sum.inl (Subtype.ext (Finset.singleton_injective h)),
            absurd (congrArg Finset.card h) (by simp [(hE₂_mem (f b)).2]),
            absurd (congrArg Finset.card h) (by simp [(hE₂_mem (f a)).2]),
            congrArg Sum.inl (hf_inj (Subtype.ext h))]
        exacts [False.elim (hnoU hi2 hj1 hj2), False.elim (hnoU hj2 hi1 hi2),
          congrArg Sum.inr (Subtype.ext ((le_antisymm hi2 hi1).symm.trans (le_antisymm hj2 hj1)))]
      have hP_part : IsIntervalPartition P u v := ⟨fun i ↦ by
        rcases hki : e.symm i with a | a <;> simp only [u, v, Sum.elim_inl, Sum.elim_inr, hki]
        · exact ⟨Finset.singleton_subset_iff.mpr (hf_in a), fun _ h1 h2 ↦
            (hfa h1 h2).elim (· ▸ (hV₁ a.1).mp a.2) (· ▸ (hE₂_mem (f a)).1)⟩
        · exact ⟨le_rfl, fun _ h1 h2 ↦
            (le_antisymm h2 h1) ▸ (hE₂_mem ⟨a.1, Finset.sdiff_subset a.2⟩).1⟩,
        fun w hw ↦ by
          have hmk (i) (hi : u i ⊆ w) (hv : w ⊆ v i) : ∃! j, u j ⊆ w ∧ w ⊆ v j :=
            ⟨i, ⟨hi, hv⟩, fun j ⟨hj1, hj2⟩ ↦ huniq hj1 hj2 hi hv⟩
          rcases hP_card hw with ⟨_, hw2⟩; rcases Nat.lt_or_eq_of_le hw2 with _ | hc2
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : w.card = 1)
            exact hmk (e (Sum.inl ⟨x, (hV₁ x).mpr hw⟩)) (by simp [u])
              (by simpa [v] using hf_in ⟨x, (hV₁ x).mpr hw⟩)
          · by_cases him : ∃ a : ↥V₁, (f a).1 = w
            · obtain ⟨a, ha⟩ := him; exact hmk (e (Sum.inl a))
                (by simpa [u, ← ha] using hf_in a) (by simpa [v] using ha.symm.le)
            · exact hmk (e (Sum.inr ⟨w, Finset.mem_sdiff.mpr ⟨(hE₂ w).mpr ⟨hw.1, hw.2, hc2⟩,
                fun hm ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp hm; him ⟨a, ha⟩⟩⟩))
                (by simp [u]) (by simp [v])⟩
      refine (le_iInf fun i ↦ Nat.cast_le.mpr ?_).trans
        (hP_part.le_stanleyDepth_monomialSubquotient hI hJ)
      rcases hki : e.symm i with a | a <;> simp only [v, Sum.elim_inl, Sum.elim_inr, hki]
      exacts [(hE₂_mem (f a)).2.ge, (hE₂_mem ⟨a.1, Finset.sdiff_subset a.2⟩).2.ge]

end DimLeTwoHallBound

/-! ### 2. Connectedness and Cohen–Macaulay graded depth -/

section CohenMacaulayGradedDepth

/-- For every proper monomial ideal `T` of `MvPolynomial σ K` over a field `K`,
`PrimeSpectrum (MvPolynomial σ K ⧸ T)` is connected. -/
theorem connectedSpace_primeSpectrum_quotient_of_isMonomialIdeal {K : Type u} {σ : Type v}
    [Field K] {T : Ideal (MvPolynomial σ K)} (hT : IsMonomialIdeal T) (hT_top : T ≠ ⊤) :
    ConnectedSpace (PrimeSpectrum (MvPolynomial σ K ⧸ T)) := by
  classical
  let S := MvPolynomial σ K
  have hnt : Nontrivial (S ⧸ T) := Ideal.Quotient.nontrivial_iff.mpr hT_top
  refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  induction e using Submodule.Quotient.induction_on with | H f =>
  have hmem (f₀ : S) (hidem : f₀ * f₀ - f₀ ∈ T) (h0 : f₀.coeff 0 = 0) : f₀ ∈ T := by
    by_contra hnot
    let deg : (σ →₀ ℕ) → ℕ := fun γ ↦ γ.sum fun _ n ↦ n
    have hne : (f₀.support.filter fun γ ↦ monomial γ (1 : K) ∉ T).Nonempty := by_contra fun hm ↦
      hnot <| f₀.as_sum ▸ Ideal.sum_mem T fun γ hγ ↦ (mul_one (f₀.coeff γ) ▸ C_mul_monomial) ▸
        T.mul_mem_left _ (by_contra fun hn ↦ Finset.filter_eq_empty_iff.mp
          (Finset.not_nonempty_iff_eq_empty.mp hm) hγ hn)
    obtain ⟨γ₀, hγ₀_m, hγ₀_min⟩ := Finset.exists_min_image _ deg hne
    obtain ⟨hγ₀_s, hγ₀_n⟩ := Finset.mem_filter.mp hγ₀_m
    have h0_sub : (f₀ * f₀ - f₀).coeff γ₀ = 0 := Finsupp.notMem_support_iff.mp fun hsp ↦
      hγ₀_n <| mem_monomialUpperSet_iff.mp <|
        (hT.idealOfUpperSet_monomialUpperSet ▸ mem_idealOfUpperSet_iff).mp hidem γ₀ hsp
    have hff : (f₀ * f₀).coeff γ₀ = 0 := by
      rw [coeff_mul]; refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      by_cases hab' : a ∈ f₀.support ∧ b ∈ f₀.support
      · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr
          (fun hbz ↦ Finsupp.mem_support_iff.mp hab'.2 (hbz ▸ h0) : b ≠ 0)
        have hdb : 1 ≤ deg b := (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)).trans_le
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu)
        have hadd : deg γ₀ = deg a + deg b := (Finset.mem_antidiagonal.mp hab) ▸
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        exact absurd (monomial_one_mem_of_le ((Finset.mem_antidiagonal.mp hab) ▸ le_self_add) <|
          by_contra fun hn ↦ absurd (hγ₀_min a (Finset.mem_filter.mpr ⟨hab'.1, hn⟩)) (by omega))
          hγ₀_n
      · rcases not_and_or.mp hab' with h | h <;> simp [Finsupp.notMem_support_iff.mp h]
    exact Finsupp.mem_support_iff.mp hγ₀_s
      (by rwa [coeff_sub, hff, zero_sub, neg_eq_zero] at h0_sub)
  have hf_idem : f * f - f ∈ T := Ideal.Quotient.eq_zero_iff_mem.mp (sub_eq_zero.mpr he)
  have hf_c : f.coeff 0 * f.coeff 0 - f.coeff 0 = 0 := by
    simpa [coeff_sub, coeff_mul] using mem_coordVarIdeal_univ_iff_coeff_zero.mp
      ((hT.le_coordVarIdeal_univ_iff_ne_top.mpr hT_top) hf_idem)
  rcases (mul_eq_zero.mp (by linear_combination hf_c : f.coeff 0 * (f.coeff 0 - 1) = 0)).imp
      id sub_eq_zero.mp with hc0 | hc1
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem f hf_idem hc0))
  · exact Or.inr (sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem (1 - f)
      (by rwa [show (1 - f) * (1 - f) - (1 - f) = f * f - f by ring])
      (by rw [coeff_sub, ← C_1, coeff_C]; simp [hc1])))).symm

/-- For every proper monomial ideal `T` of `MvPolynomial σ K` on finitely many variables `σ` over
a field `K` whose quotient `S ⧸ T` is Cohen–Macaulay, the graded depth of `S ⧸ T` equals its
Krull dimension: `(mvPolyGradedDepth K σ (S ⧸ T) : WithBot ℕ∞) = ringKrullDim (S ⧸ T)`. -/
theorem mvPolyGradedDepth_quotient_eq_ringKrullDim_of_isCohenMacaulay {K : Type u} {σ : Type v}
    [Field K] [Finite σ] {T : Ideal (MvPolynomial σ K)} (hT : IsMonomialIdeal T)
    (hT_top : T ≠ ⊤) (hCM : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K ⧸ T)) :
    (mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ T) : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial σ K ⧸ T) := by
  let S := MvPolynomial σ K; let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  let m : Ideal (S ⧸ T) := 𝔪.map (algebraMap S (S ⧸ T))
  have h𝔪_max : 𝔪.IsMaximal := isMaximal_coordVarIdeal_univ K σ
  have hm : m.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mpr
    ((DoubleQuot.quotQuotEquivQuotOfLE
      (hT.le_coordVarIdeal_univ_iff_ne_top.mpr hT_top)).toMulEquiv.isField
      (@Field.toIsField (S ⧸ 𝔪) (Ideal.Quotient.field 𝔪)))
  have hconn := connectedSpace_primeSpectrum_quotient_of_isMonomialIdeal hT hT_top
  obtain ⟨_, hd_dim, _, hd_ht, _⟩ :=
    Ring.exists_dim_of_isCohenMacaulay_of_connectedSpace K (S ⧸ T)
  rw [mvPolyGradedDepth_def,
    Ideal.depth_restrictScalars_eq_map (A := S) (S := S ⧸ T) (N := S ⧸ T) 𝔪,
    TauCeti.Ring.IsCohenMacaulay.grade_eq_height m, hd_ht m, hd_dim]

/-- For every proper monomial ideal `T` of `MvPolynomial σ K` on finitely many variables `σ` over
a field `K` whose quotient `S ⧸ T` is Cohen–Macaulay of Krull dimension `d : ℕ∞`,
`mvPolyGradedDepth K σ (S ⧸ T) = d`. -/
theorem mvPolyGradedDepth_quotient_eq_of_isCohenMacaulay {K : Type u} {σ : Type v} [Field K]
    [Finite σ] {T : Ideal (MvPolynomial σ K)} (hT : IsMonomialIdeal T) (hT_top : T ≠ ⊤)
    (hCM : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K ⧸ T))
    {d : ℕ∞} (hdim : ringKrullDim (MvPolynomial σ K ⧸ T) = d) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ T) = d :=
  WithBot.coe_injective <|
    (mvPolyGradedDepth_quotient_eq_ringKrullDim_of_isCohenMacaulay hT hT_top hCM).trans hdim

end CohenMacaulayGradedDepth

end PaperLib.MvPolynomial
