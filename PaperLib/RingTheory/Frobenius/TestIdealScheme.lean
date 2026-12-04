module

public import PaperLib.RingTheory.Frobenius.TestIdeal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Finite

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Frobenius

/-!
# $F$-Pure Thresholds, Finite-Field Base Change, and Scheme-Level Test Ideals

This module extends `PaperLib.RingTheory.Frobenius.TestIdeal` with:
- Positivity, attainment, and the forbidden interval `(a / p^e, a / (p^e - 1))` for the $F$-pure
  threshold (`Ideal.fPureThreshold_spec`, `Ideal.fPureThreshold_notMem_Ioo`, BMS2 Prop. 4.3).
- Commutation of `Ideal.testIdeal` with ring isomorphisms, localization (`Localization.Away r`),
  and tensor products over finite extensions of finite fields (`k' ⊗[k] R`), together with equality
  of $F$-jumping numbers and $F$-pure thresholds (Hara–Takagi Thm. 3.3 / Mustață Prop. 2.1).
- Scheme-level generalized test ideal sheaves (`AlgebraicGeometry.Scheme.testIdeal`), $F$-jumping
  numbers (`AlgebraicGeometry.Scheme.fJumpingNumbers`), and $F$-pure thresholds
  (`AlgebraicGeometry.Scheme.fPureThreshold`), with affine agreement and open-cover union formulas.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Ideal.fPureThreshold_spec`, `Ideal.fPureThreshold_pos`,
  `Ideal.fPureThreshold_mem_fJumpingNumbers`, `Ideal.fPureThreshold_le_iff_testIdeal_ne_top`,
  `Ideal.fPureThreshold_notMem_Ioo`
- `Ideal.map_testIdeal_ringEquiv`, `Ideal.map_testIdeal_localizationAway`,
  `Ideal.map_testIdeal_finiteField_tensor`, `Ideal.fJumpingNumbers_finiteField_tensor`,
  `Ideal.fPureThreshold_finiteField_tensor`
- `AlgebraicGeometry.Scheme.testIdeal`, `AlgebraicGeometry.Scheme.ideal_testIdeal_eq`,
  `AlgebraicGeometry.Scheme.IsFJumpingNumber`, `AlgebraicGeometry.Scheme.fJumpingNumbers`,
  `AlgebraicGeometry.Scheme.fPureThreshold`,
  `AlgebraicGeometry.Scheme.fJumpingNumbers_eq_of_isAffine`,
  `AlgebraicGeometry.Scheme.fPureThreshold_eq_of_isAffine`,
  `AlgebraicGeometry.Scheme.fJumpingNumbers_eq_iUnion_of_iSup_eq_top`
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory

universe u

namespace Ideal

section FPureThresholdAndBaseChange

private lemma mem_fJumpingNumbers_span_singleton_sub_nat {R : Type*} [CommRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) {g : R} (hg : g ∈ nonZeroDivisors R) :
    ∀ (a : ℕ) {c : ℝ}, (a : ℝ) < c → c ∈ (Ideal.span {g}).fJumpingNumbers p →
      c - (a : ℝ) ∈ (Ideal.span {g}).fJumpingNumbers p
  | 0, _, _, hc => by simpa using hc
  | a + 1, c, ha_lt, hc => by
    have hc1 : 1 < c := by push_cast at ha_lt; linarith
    have hc' := (mem_fJumpingNumbers_span_singleton_sub_one_iff p hflat hfin hg hc1).mp hc
    have ha' : (a : ℝ) < c - 1 := by push_cast at ha_lt; linarith
    have ih := mem_fJumpingNumbers_span_singleton_sub_nat p hflat hfin hg a ha' hc'
    push_cast
    convert ih using 1
    ring

/-- If `(I : Submodule R R).annihilator = ⊥` and `I ≠ ⊤`, then `0 < I.fPureThreshold p`,
`I.fPureThreshold p ∈ I.fJumpingNumbers p`, `I.testIdeal p (I.fPureThreshold p) ≠ ⊤`, and
`I.testIdeal p c = ⊤` for all `c < I.fPureThreshold p`. -/
theorem fPureThreshold_spec {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) {I : Ideal R}
    (hann : (I : Submodule R R).annihilator = ⊥) (hI_ne : I ≠ ⊤) :
    0 < I.fPureThreshold p ∧
      I.fPureThreshold p ∈ I.fJumpingNumbers p ∧
      I.testIdeal p (I.fPureThreshold p) ≠ ⊤ ∧
      (∀ c : ℝ, c < I.fPureThreshold p → I.testIdeal p c = ⊤) := by
  classical
  obtain ⟨δ, hδ_pos, hδ_top⟩ := exists_gt_testIdeal_zero_eq_top p hflat hfin hann
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ I.testIdeal p c ≠ ⊤}
  have hS_bdd : BddBelow S := ⟨δ, fun c ⟨_, hc_ne⟩ ↦ by
    by_contra hlt
    exact hc_ne (hδ_top c (le_of_not_ge hlt))⟩
  have hS_nonempty : S.Nonempty := by
    let r : ℕ := G.card + 1
    refine ⟨(r : ℝ), Nat.cast_nonneg r, ?_⟩
    have hle_I : I.testIdeal p (r : ℝ) ≤ I := by
      rw [testIdeal_def]
      refine iSup_le fun e ↦ (le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)).mp ?_
      have hceil : ⌈(r : ℝ) * (p : ℝ) ^ (e : ℕ)⌉₊ = r * p ^ (e : ℕ) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ceil_natCast]
      rw [hceil, ← hG]
      have _ : ExpChar R p := .prime Fact.out
      have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
      rw [Ideal.bracketPow_pow_eq_map_iterateFrobenius hp0, ← Ideal.frobeniusBracketPow_def]
      have hpe : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
      have hle_exp : G.card * (p ^ (e : ℕ) - 1) + 1 ≤ r * p ^ (e : ℕ) := by
        dsimp only [r]
        zify [hpe]
        nlinarith
      exact (Ideal.pow_le_pow_right hle_exp).trans
        (Ideal.pow_le_frobeniusBracketPow_span_finset G p (e : ℕ))
    exact fun htop ↦ hI_ne (top_le_iff.mp (htop ▸ hle_I))
  let α : ℝ := sInf S
  have hδ_le_α : δ ≤ α := le_csInf hS_nonempty fun c ⟨_, hc_ne⟩ ↦ by
    by_contra hlt
    exact hc_ne (hδ_top c (le_of_not_ge hlt))
  have hα_pos : 0 < α := lt_of_lt_of_le hδ_pos hδ_le_α
  have hlt_α_top : ∀ c : ℝ, c < α → I.testIdeal p c = ⊤ := fun c hc_lt ↦ by
    by_cases hc0 : c < 0
    · exact I.testIdeal_of_nonpos (Fact.out : p.Prime).ne_zero hc0.le
    · by_contra hne
      exact not_le_of_gt hc_lt (csInf_le hS_bdd ⟨le_of_not_gt hc0, hne⟩)
  have hα_ne_top : I.testIdeal p α ≠ ⊤ := by
    obtain ⟨ε, hε_pos, hε_eq⟩ := exists_gt_testIdeal_eq_of_pos p hflat hfin I hα_pos
    obtain ⟨c, hcS, hc_lt⟩ := (csInf_lt_iff hS_bdd hS_nonempty).mp (lt_add_of_pos_right α hε_pos)
    have hα_le_c : α ≤ c := csInf_le hS_bdd hcS
    rw [← hε_eq c ⟨hα_le_c, hc_lt.le⟩]
    exact hcS.2
  have hα_mem : α ∈ I.fJumpingNumbers p :=
    ⟨hα_pos, fun c' _ hc'_lt ↦ by
      rw [hlt_α_top c' hc'_lt]
      exact hα_ne_top.symm⟩
  have hJ_bdd : BddBelow (I.fJumpingNumbers p) := ⟨0, fun c hc ↦ hc.1.le⟩
  have hα_eq_fpt : I.fPureThreshold p = α := by
    rw [fPureThreshold_def]
    refine le_antisymm (csInf_le hJ_bdd hα_mem)
      (le_csInf ⟨α, hα_mem⟩ fun β hβ ↦ ?_)
    by_contra hlt
    have htop := hlt_α_top β (lt_of_not_ge hlt)
    exact hβ.2 0 le_rfl hβ.1 ((I.testIdeal_zero (Fact.out : p.Prime).ne_zero).trans htop.symm)
  rw [hα_eq_fpt]
  exact ⟨hα_pos, hα_mem, hα_ne_top, hlt_α_top⟩

/-- Positivity of `I.fPureThreshold p` for a faithful proper ideal `I`. -/
theorem fPureThreshold_pos {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) {I : Ideal R}
    (hann : (I : Submodule R R).annihilator = ⊥) (hI_ne : I ≠ ⊤) :
    0 < I.fPureThreshold p :=
  (fPureThreshold_spec p hflat hfin hann hI_ne).1

/-- Attainment of `I.fPureThreshold p` in `I.fJumpingNumbers p` for a faithful proper ideal `I`. -/
theorem fPureThreshold_mem_fJumpingNumbers {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    {I : Ideal R} (hann : (I : Submodule R R).annihilator = ⊥) (hI_ne : I ≠ ⊤) :
    I.fPureThreshold p ∈ I.fJumpingNumbers p :=
  (fPureThreshold_spec p hflat hfin hann hI_ne).2.1

/-- Characterization `I.fPureThreshold p ≤ c ↔ I.testIdeal p c ≠ ⊤` for a faithful proper ideal
`I`. -/
theorem fPureThreshold_le_iff_testIdeal_ne_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) {I : Ideal R} (hann : (I : Submodule R R).annihilator = ⊥)
    (hI_ne : I ≠ ⊤) {c : ℝ} :
    I.fPureThreshold p ≤ c ↔ I.testIdeal p c ≠ ⊤ := by
  obtain ⟨_, _, hfpt_ne, hlt_top⟩ := fPureThreshold_spec p hflat hfin hann hI_ne
  refine ⟨fun hle htop ↦ hfpt_ne (top_le_iff.mp (htop ▸ I.testIdeal_anti p hle)),
    fun hne ↦ le_of_not_gt fun hlt ↦ hne (hlt_top c hlt)⟩

/-- For any non-zero-divisor `g ∈ nonZeroDivisors R`, `(Ideal.span {g}).annihilator = ⊥`. -/
theorem annihilator_span_singleton_eq_bot {R : Type*} [CommRing R] {g : R}
    (hg : g ∈ nonZeroDivisors R) :
    (Ideal.span {g} : Submodule R R).annihilator = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  have hrg : r * g = 0 := Submodule.mem_annihilator.mp hr g (Ideal.mem_span_singleton_self g)
  exact (mem_nonZeroDivisors_iff.mp hg).2 r hrg

/-- **Forbidden interval for the $F$-pure threshold (`eq_fpt_interval`, BMS2 Prop. 4.3)**: for
`g ∈ nonZeroDivisors R` with `¬ IsUnit g`, `1 ≤ e`, and any `a : ℕ`,
`(Ideal.span {g}).fPureThreshold p ∉ Set.Ioo (a / p ^ e) (a / (p ^ e - 1))`. -/
theorem fPureThreshold_notMem_Ioo {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    {g : R} (hg : g ∈ nonZeroDivisors R) (hnu : ¬ IsUnit g) {e : ℕ} (he : 1 ≤ e) (a : ℕ) :
    (Ideal.span {g}).fPureThreshold p ∉
      Set.Ioo ((a : ℝ) / (p : ℝ) ^ e) ((a : ℝ) / ((p : ℝ) ^ e - 1)) := by
  rintro ⟨hgt, hlt⟩
  have hI_ne : Ideal.span {g} ≠ ⊤ := fun htop ↦
    hnu (Ideal.span_singleton_eq_top.mp htop)
  have hann := annihilator_span_singleton_eq_bot hg
  have hfpt_mem := fPureThreshold_mem_fJumpingNumbers p hflat hfin hann hI_ne
  let α := (Ideal.span {g}).fPureThreshold p
  have hpe_ge2 : 2 ≤ p ^ e := by
    calc 2 ≤ p ^ 1 := by simpa using (Fact.out : p.Prime).two_le
      _ ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos he
  have hpe_real : (2 : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast hpe_ge2
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by linarith
  have hpe1_pos : (0 : ℝ) < (p : ℝ) ^ e - 1 := by linarith
  have hmul_mem : (p : ℝ) ^ e * α ∈ (Ideal.span {g}).fJumpingNumbers p :=
    pow_char_mul_mem_fJumpingNumbers p hflat hfin hfpt_mem e
  have ha_lt_mul : (a : ℝ) < (p : ℝ) ^ e * α := by
    have h1 := (div_lt_iff₀ hpe_pos).mp hgt
    linarith
  have hsub_mem : (p : ℝ) ^ e * α - (a : ℝ) ∈ (Ideal.span {g}).fJumpingNumbers p :=
    mem_fJumpingNumbers_span_singleton_sub_nat p hflat hfin hg a ha_lt_mul hmul_mem
  have hsub_lt_α : (p : ℝ) ^ e * α - (a : ℝ) < α := by
    have h2 := (lt_div_iff₀ hpe1_pos).mp hlt
    linarith
  have hα_le : α ≤ (p : ℝ) ^ e * α - (a : ℝ) :=
    csInf_le ⟨0, fun c hc ↦ hc.1.le⟩ hsub_mem
  linarith

private lemma map_bracketPow_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (J : Ideal R) (q : ℕ) :
    (J.bracketPow q).map e.toRingHom = (J.map e.toRingHom).bracketPow q := by
  rw [Ideal.bracketPow_def, Ideal.bracketPow_def, Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨e r, Ideal.mem_map_of_mem e.toRingHom hr, (map_pow e.toRingHom r q).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, rfl⟩ := e.surjective s
    have hrJ : r ∈ J := by
      have hcomap : (J.map e.toRingHom).comap e.toRingHom = J :=
        Ideal.comap_map_of_bijective e.toRingHom e.bijective
      exact hcomap ▸ hs
    exact ⟨r ^ q, ⟨r, hrJ, rfl⟩, map_pow e.toRingHom r q⟩

private lemma map_frobeniusRoot_ringEquiv_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (p k : ℕ) (I : Ideal R) :
    (I.frobeniusRoot p k).map e.toRingHom ≤ (I.map e.toRingHom).frobeniusRoot p k := by
  rw [frobeniusRoot_def, frobeniusRoot_def]
  refine le_sInf fun JS hJS ↦ Ideal.map_le_iff_le_comap.mpr (sInf_le ?_)
  have hc := Ideal.comap_mono (f := e.toRingHom) hJS
  rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc
  refine hc.trans ?_
  have hmap_comap : (JS.comap e.toRingHom).map e.toRingHom = JS :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective JS
  have hbr : ((JS.comap e.toRingHom).bracketPow (p ^ k)).map e.toRingHom =
      JS.bracketPow (p ^ k) := by
    rw [map_bracketPow_ringEquiv, hmap_comap]
  rw [← hbr, Ideal.comap_map_of_bijective e.toRingHom e.bijective]

/-- Transport of `Ideal.frobeniusRoot` along a ring equivalence `e : R ≃+* S`. -/
theorem map_frobeniusRoot_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (p k : ℕ) (I : Ideal R) :
    (I.frobeniusRoot p k).map e.toRingHom = (I.map e.toRingHom).frobeniusRoot p k := by
  refine le_antisymm (map_frobeniusRoot_ringEquiv_le e p k I) ?_
  have hsymm := Ideal.map_mono (f := e.toRingHom)
    (map_frobeniusRoot_ringEquiv_le e.symm p k (I.map e.toRingHom))
  have hcomp_S : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by
    ext x
    exact e.apply_symm_apply x
  have hcomp_R : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
    ext x
    exact e.symm_apply_apply x
  rwa [Ideal.map_map, hcomp_S, Ideal.map_id, Ideal.map_map, hcomp_R, Ideal.map_id] at hsymm

/-- Transport of `Ideal.testIdeal` along a ring equivalence `e : R ≃+* S`. -/
theorem map_testIdeal_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (p : ℕ) (I : Ideal R) (c : ℝ) :
    (I.testIdeal p c).map e.toRingHom = (I.map e.toRingHom).testIdeal p c := by
  rw [testIdeal_def, testIdeal_def, Ideal.map_iSup]
  refine iSup_congr fun k ↦ ?_
  rw [map_frobeniusRoot_ringEquiv, Ideal.map_pow]

/-- Transport of `Ideal.fJumpingNumbers` along a ring equivalence `e : R ≃+* S`. -/
theorem fJumpingNumbers_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (p : ℕ) (I : Ideal R) :
    (I.map e.toRingHom).fJumpingNumbers p = I.fJumpingNumbers p := by
  ext c
  simp only [mem_fJumpingNumbers_iff, isFJumpingNumber_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun c' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ not_congr ?_
  rw [← map_testIdeal_ringEquiv, ← map_testIdeal_ringEquiv]
  exact ⟨fun h ↦ by
      have hc := congrArg (Ideal.comap e.toRingHom) h
      rwa [Ideal.comap_map_of_bijective e.toRingHom e.bijective,
        Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc,
    congrArg (Ideal.map e.toRingHom)⟩

/-- Transport of `Ideal.fPureThreshold` along a ring equivalence `e : R ≃+* S`. -/
theorem fPureThreshold_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (p : ℕ) (I : Ideal R) :
    (I.map e.toRingHom).fPureThreshold p = I.fPureThreshold p := by
  rw [fPureThreshold_def, fPureThreshold_def, fJumpingNumbers_ringEquiv]

/-- **Localization compatibility of generalized test ideals**:
`(I.testIdeal p c).map (algebraMap R (Localization.Away r)) =
(I.map (algebraMap R (Localization.Away r))).testIdeal p c`. -/
theorem map_testIdeal_localizationAway {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (r : R) (I : Ideal R) (c : ℝ) :
    (I.testIdeal p c).map (algebraMap R (Localization.Away r)) =
      (I.map (algebraMap R (Localization.Away r))).testIdeal p c := by
  rw [testIdeal_def, testIdeal_def, Ideal.map_iSup]
  refine iSup_congr fun e ↦ ?_
  rw [map_frobeniusRoot_localizationAway p hflat hfin (e : ℕ) r, Ideal.map_pow]

/-- **Finite-field extension base change of generalized test ideals (Hara–Takagi Thm. 3.3 /
Mustață Prop. 2.1, `thm_ext_test`)**: for a finite field `k` of prime characteristic `p`, a finite
field extension `k ⊆ k'`, and a Noetherian `k`-algebra `R` with flat and finite Frobenius,
extending `I ⊆ R` to `k' ⊗[k] R` commutes with `testIdeal`. -/
theorem map_testIdeal_finiteField_tensor {k k' R : Type*} [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [CommRing R]
    [Algebra k R] [IsNoetherianRing R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (I : Ideal R) (c : ℝ) :
    (I.testIdeal p c).map
        (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom =
      (I.map (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
        ).testIdeal p c := by
  rw [testIdeal_def, testIdeal_def, Ideal.map_iSup]
  refine iSup_congr fun e ↦ ?_
  rw [map_frobeniusRoot_finiteField_tensor p hflat hfin (e : ℕ), Ideal.map_pow]

private lemma comap_map_includeRight_eq_self {k k' R : Type*} [Field k] [Field k'] [Algebra k k']
    [CommRing R] [Algebra k R] (J : Ideal R) :
    (J.map (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom).comap
        (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom = J := by
  let inc : R →+* k' ⊗[k] R :=
    (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k k').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k k').injective)
  have hπ1 : π 1 = 1 := by
    have h1 := LinearMap.congr_fun hπ 1
    change π (algebraMap k k' 1) = 1 at h1
    rwa [map_one] at h1
  let ρ : (k' ⊗[k] R) →ₗ[k] R :=
    (TensorProduct.lid k R).toLinearMap.comp (π.rTensor R)
  have hρ_inc : ∀ r : R, ρ (inc r) = r := fun r ↦ by
    change (TensorProduct.lid k R) (π 1 ⊗ₜ[k] r) = r
    rw [hπ1, TensorProduct.lid_tmul, one_smul]
  have hρ_mul_inc : ∀ (z : k' ⊗[k] R) (a : R), ρ (z * inc a) = ρ z * a := fun z a ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c r =>
      have hinc_a : inc a = (1 : k') ⊗ₜ[k] a := rfl
      rw [hinc_a]
      dsimp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, smul_mul_assoc]
    | add z₁ z₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
  have hmem_J : ∀ w ∈ J.map inc, ∀ t : k' ⊗[k] R, ρ (t * w) ∈ J := by
    intro w hw
    rw [Ideal.map] at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      intro t
      obtain ⟨a, ha, rfl⟩ := hy
      rw [hρ_mul_inc]
      exact J.mul_mem_left _ ha
    | zero =>
      intro t
      rw [mul_zero, map_zero]
      exact J.zero_mem
    | add u v _ _ ihu ihv =>
      intro t
      rw [mul_add, map_add]
      exact J.add_mem (ihu t) (ihv t)
    | smul s u _ ihu =>
      intro t
      change ρ (t * (s * u)) ∈ J
      rw [← mul_assoc]
      exact ihu (t * s)
  have h1 := hmem_J (inc x) hx 1
  rwa [one_mul, hρ_inc] at h1

/-- **Invariance of $F$-jumping numbers under finite extensions of finite fields (Mustață Prop. 2.1,
`thm_ext_test`)**: for `I : Ideal R` over a finite field `k` of prime characteristic `p` and a
finite field extension `k ⊆ k'`, `I` and `I · (k' ⊗[k] R)` have the same $F$-jumping numbers. -/
theorem fJumpingNumbers_finiteField_tensor {k k' R : Type*} [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [CommRing R]
    [Algebra k R] [IsNoetherianRing R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (I : Ideal R) :
    (I.map (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
      ).fJumpingNumbers p = I.fJumpingNumbers p := by
  let inc := (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
  ext c
  simp only [mem_fJumpingNumbers_iff, isFJumpingNumber_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun c' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ not_congr ?_
  rw [← map_testIdeal_finiteField_tensor p hflat hfin I c',
    ← map_testIdeal_finiteField_tensor p hflat hfin I c]
  exact ⟨fun h ↦ by
      have hc := congrArg (Ideal.comap inc) h
      rwa [comap_map_includeRight_eq_self (k := k) (k' := k'),
        comap_map_includeRight_eq_self (k := k) (k' := k')] at hc,
    congrArg (Ideal.map inc)⟩

/-- **Invariance of the $F$-pure threshold under finite extensions of finite fields**:
`(I · (k' ⊗[k] R)).fPureThreshold p = I.fPureThreshold p`. -/
theorem fPureThreshold_finiteField_tensor {k k' R : Type*} [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [CommRing R]
    [Algebra k R] [IsNoetherianRing R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (I : Ideal R) :
    (I.map (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
      ).fPureThreshold p = I.fPureThreshold p := by
  rw [fPureThreshold_def, fPureThreshold_def, fJumpingNumbers_finiteField_tensor p hflat hfin I]

end FPureThresholdAndBaseChange

end Ideal

/-! ### 2. Scheme-level generalized test ideal sheaves, $F$-jumping numbers, and $F$-pure thresholds
-/

namespace AlgebraicGeometry.Scheme

/-- Predicate bundling that every nonempty affine open chart `U : Y.affineOpens` of `Y` is a
Noetherian ring of prime characteristic `p` with flat and finite Frobenius (satisfied by every
regular $F$-finite Noetherian scheme of characteristic `p`). -/
def IsFFiniteRegularOfChar (p : ℕ) (Y : Scheme.{u}) : Prop :=
  ∃ (_ : Fact p.Prime), ∀ U : Y.affineOpens, (U.1 : Set Y).Nonempty →
    ∃ (_ : IsNoetherianRing Γ(Y, U.1)) (_ : CharP Γ(Y, U.1) p),
      (_root_.frobenius ↥Γ(Y, U.1) p).Flat ∧ (_root_.frobenius ↥Γ(Y, U.1) p).Finite

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.IsFFiniteRegularOfChar`. -/
theorem isFFiniteRegularOfChar_def (p : ℕ) (Y : Scheme.{u}) :
    Y.IsFFiniteRegularOfChar p =
      (∃ (_ : Fact p.Prime), ∀ U : Y.affineOpens, (U.1 : Set Y).Nonempty →
        ∃ (_ : IsNoetherianRing Γ(Y, U.1)) (_ : CharP Γ(Y, U.1) p),
          (_root_.frobenius ↥Γ(Y, U.1) p).Flat ∧ (_root_.frobenius ↥Γ(Y, U.1) p).Finite) :=
  rfl

/-- Equivalence characterization for `AlgebraicGeometry.Scheme.IsFFiniteRegularOfChar`. -/
theorem isFFiniteRegularOfChar_iff (p : ℕ) (Y : Scheme.{u}) :
    Y.IsFFiniteRegularOfChar p ↔
      ∃ (_ : Fact p.Prime), ∀ U : Y.affineOpens, (U.1 : Set Y).Nonempty →
        ∃ (_ : IsNoetherianRing Γ(Y, U.1)) (_ : CharP Γ(Y, U.1) p),
          (_root_.frobenius ↥Γ(Y, U.1) p).Flat ∧ (_root_.frobenius ↥Γ(Y, U.1) p).Finite :=
  Iff.rfl

/-- The *generalized test ideal sheaf* `τ(I^c) : Y.IdealSheafData` of an ideal sheaf `I` on `Y` at
prime `p` and real exponent `c : ℝ`. -/
noncomputable def testIdeal (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) (c : ℝ) :
    Y.IdealSheafData :=
  IdealSheafData.ofIdeals fun U ↦ (I.ideal U).testIdeal p c

/-- Definitional formula for `AlgebraicGeometry.Scheme.testIdeal`. -/
theorem testIdeal_def (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) (c : ℝ) :
    Y.testIdeal p I c = IdealSheafData.ofIdeals fun U ↦ (I.ideal U).testIdeal p c :=
  rfl

/-- `Scheme.testIdeal` is antitone in the exponent `c : ℝ`. -/
theorem testIdeal_anti (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) {c₁ c₂ : ℝ}
    (h : c₁ ≤ c₂) :
    Y.testIdeal p I c₂ ≤ Y.testIdeal p I c₁ :=
  IdealSheafData.ofIdeals_mono fun U ↦ (I.ideal U).testIdeal_anti p h

/-- `Scheme.testIdeal` is monotone in the ideal sheaf `I`. -/
theorem testIdeal_mono (p : ℕ) (Y : Scheme.{u}) {I₁ I₂ : Y.IdealSheafData} (h : I₁ ≤ I₂)
    (c : ℝ) :
    Y.testIdeal p I₁ c ≤ Y.testIdeal p I₂ c :=
  IdealSheafData.ofIdeals_mono fun U ↦ Ideal.testIdeal_mono p (h U) c

/-- For `c ≤ 0` and `p ≠ 0`, `Y.testIdeal p I c = ⊤`. -/
theorem testIdeal_of_nonpos {p : ℕ} (hp : p ≠ 0) (Y : Scheme.{u}) (I : Y.IdealSheafData)
    {c : ℝ} (hc : c ≤ 0) :
    Y.testIdeal p I c = ⊤ := by
  rw [testIdeal_def, show (fun U : Y.affineOpens ↦ (I.ideal U).testIdeal p c) = ⊤ from
    funext fun U ↦ (I.ideal U).testIdeal_of_nonpos hp hc]
  exact IdealSheafData.ofIdeals_ideal ⊤

/-- On any scheme `Y` satisfying `Y.IsFFiniteRegularOfChar p`, the affine sections of
`Y.testIdeal p I c` on every chart `U : Y.affineOpens` equal `(I.ideal U).testIdeal p c`. -/
theorem ideal_testIdeal_eq {p : ℕ} {Y : Scheme.{u}} (hY : Y.IsFFiniteRegularOfChar p)
    (I : Y.IdealSheafData) (c : ℝ) (U : Y.affineOpens) :
    (Y.testIdeal p I c).ideal U = (I.ideal U).testIdeal p c := by
  obtain ⟨_, hYU⟩ := hY
  let fam : ∀ V : Y.affineOpens, Ideal Γ(Y, V.1) := fun V ↦ (I.ideal V).testIdeal p c
  have hbasic : ∀ (V : Y.affineOpens) (f : Γ(Y, V.1)),
      (fam V).map (Y.presheaf.map (homOfLE <| Y.basicOpen_le f).op).hom =
        fam (Y.affineBasicOpen f) := fun V f ↦ by
    rcases Set.eq_empty_or_nonempty (Y.basicOpen f : Set Y) with hemp | hne_f
    · have hemp' : Y.basicOpen f = ⊥ := TopologicalSpace.Opens.coe_inj.mp hemp
      have hsub : Subsingleton Γ(Y, Y.basicOpen f) := by
        rw [hemp']
        exact CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
      exact Ideal.ext fun x ↦
        ⟨fun _ ↦ @Subsingleton.elim Γ(Y, Y.basicOpen f) hsub x 0 ▸ zero_mem _,
         fun _ ↦ @Subsingleton.elim Γ(Y, Y.basicOpen f) hsub x 0 ▸
           map_zero (Y.presheaf.map (homOfLE <| Y.basicOpen_le f).op).hom ▸
             Ideal.mem_map_of_mem _ (zero_mem _)⟩
    · have hne_V : (V.1 : Set Y).Nonempty := hne_f.mono (Y.basicOpen_le f)
      obtain ⟨_, _, hflat, hfin⟩ := hYU V hne_V
      let _ : Algebra Γ(Y, V.1) Γ(Y, Y.basicOpen f) :=
        (Y.presheaf.map (homOfLE <| Y.basicOpen_le f).op).hom.toAlgebra
      have _ : IsLocalization.Away f Γ(Y, Y.basicOpen f) := V.2.isLocalization_basicOpen f
      let eqv : Localization.Away f ≃+* Γ(Y, Y.basicOpen f) :=
        (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
          Γ(Y, Y.basicOpen f)).toRingEquiv
      have hhom : (Y.presheaf.map (homOfLE <| Y.basicOpen_le f).op).hom =
          eqv.toRingHom.comp (algebraMap Γ(Y, V.1) (Localization.Away f)) := by
        ext x
        exact ((IsLocalization.algEquiv (Submonoid.powers f)
          (Localization.Away f) Γ(Y, Y.basicOpen f)).commutes x).symm
      dsimp only [fam]
      rw [hhom, ← Ideal.map_map, Ideal.map_testIdeal_localizationAway p hflat hfin f,
        Ideal.map_testIdeal_ringEquiv eqv, Ideal.map_map, ← hhom, I.map_ideal_basicOpen V f]
      rfl
  let J : Y.IdealSheafData := { ideal := fam, map_ideal_basicOpen := hbasic }
  change (IdealSheafData.ofIdeals J.ideal).ideal U = J.ideal U
  rw [IdealSheafData.ofIdeals_ideal]

/-- Predicate that `c : ℝ` is an *$F$-jumping number* of `I : Y.IdealSheafData` on `Y`. -/
def IsFJumpingNumber (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) (c : ℝ) : Prop :=
  0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → Y.testIdeal p I c' ≠ Y.testIdeal p I c

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.IsFJumpingNumber`. -/
theorem isFJumpingNumber_def (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) (c : ℝ) :
    Y.IsFJumpingNumber p I c =
      (0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → Y.testIdeal p I c' ≠ Y.testIdeal p I c) :=
  rfl

/-- Set of *$F$-jumping numbers* of `I : Y.IdealSheafData` on `Y`. -/
def fJumpingNumbers (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) : Set ℝ :=
  {c : ℝ | Y.IsFJumpingNumber p I c}

/-- Definitional formula for `AlgebraicGeometry.Scheme.fJumpingNumbers`. -/
theorem fJumpingNumbers_def (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) :
    Y.fJumpingNumbers p I = {c : ℝ | Y.IsFJumpingNumber p I c} :=
  rfl

/-- Membership characterization for `AlgebraicGeometry.Scheme.fJumpingNumbers`. -/
@[simp]
theorem mem_fJumpingNumbers_iff (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) (c : ℝ) :
    c ∈ Y.fJumpingNumbers p I ↔ Y.IsFJumpingNumber p I c :=
  Iff.rfl

/-- The *$F$-pure threshold* `fpt(Y, I)` of an ideal sheaf `I` on `Y`. -/
noncomputable def fPureThreshold (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) : ℝ :=
  sInf (Y.fJumpingNumbers p I)

/-- Definitional formula for `AlgebraicGeometry.Scheme.fPureThreshold`. -/
theorem fPureThreshold_def (p : ℕ) (Y : Scheme.{u}) (I : Y.IdealSheafData) :
    Y.fPureThreshold p I = sInf (Y.fJumpingNumbers p I) :=
  rfl

/-- On an affine scheme `Y` satisfying `Y.IsFFiniteRegularOfChar p`, `Y.fJumpingNumbers p I`
coincides with `(I.ideal ⟨⊤, isAffineOpen_top Y⟩).fJumpingNumbers p`. -/
theorem fJumpingNumbers_eq_of_isAffine {p : ℕ} {Y : Scheme.{u}} [IsAffine Y]
    (hY : Y.IsFFiniteRegularOfChar p) (I : Y.IdealSheafData) :
    Y.fJumpingNumbers p I = (I.ideal ⟨⊤, isAffineOpen_top Y⟩).fJumpingNumbers p := by
  let Utop : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  ext c
  simp only [fJumpingNumbers_def, Set.mem_ofPred_eq, isFJumpingNumber_def,
    Ideal.mem_fJumpingNumbers_iff, Ideal.isFJumpingNumber_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun c' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ not_congr ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ideal_testIdeal_eq hY I c' Utop, ← ideal_testIdeal_eq hY I c Utop, h]
  · refine IdealSheafData.le_of_isAffine ?_ |>.antisymm (IdealSheafData.le_of_isAffine ?_)
    · rw [ideal_testIdeal_eq hY I c' Utop, ideal_testIdeal_eq hY I c Utop, h]
    · rw [ideal_testIdeal_eq hY I c' Utop, ideal_testIdeal_eq hY I c Utop, h]

/-- On an affine scheme `Y` satisfying `Y.IsFFiniteRegularOfChar p`, `Y.fPureThreshold p I`
coincides with `(I.ideal ⟨⊤, isAffineOpen_top Y⟩).fPureThreshold p`. -/
theorem fPureThreshold_eq_of_isAffine {p : ℕ} {Y : Scheme.{u}} [IsAffine Y]
    (hY : Y.IsFFiniteRegularOfChar p) (I : Y.IdealSheafData) :
    Y.fPureThreshold p I = (I.ideal ⟨⊤, isAffineOpen_top Y⟩).fPureThreshold p := by
  rw [fPureThreshold_def, Ideal.fPureThreshold_def, fJumpingNumbers_eq_of_isAffine hY I]

/-- **Finite affine open-cover union of $F$-jumping numbers (`main.tex:517–519`)**: if a finite
family `U : ι → Y.affineOpens` covers `Y` (`⨆ i, (U i).1 = ⊤`) on a scheme `Y` satisfying
`Y.IsFFiniteRegularOfChar p`, then `Y.fJumpingNumbers p I = ⋃ i, (I.ideal (U i)).fJumpingNumbers p`.
-/
theorem fJumpingNumbers_eq_iUnion_of_iSup_eq_top {p : ℕ} {Y : Scheme.{u}}
    (hY : Y.IsFFiniteRegularOfChar p) {ι : Type*} [Finite ι] (U : ι → Y.affineOpens)
    (hcov : ⨆ i, (U i).1 = ⊤) (I : Y.IdealSheafData) :
    Y.fJumpingNumbers p I = ⋃ i : ι, (I.ideal (U i)).fJumpingNumbers p := by
  obtain ⟨_, hYU⟩ := hY
  ext c
  simp only [fJumpingNumbers_def, Set.mem_ofPred_eq, isFJumpingNumber_def, Set.mem_iUnion,
    Ideal.mem_fJumpingNumbers_iff, Ideal.isFJumpingNumber_iff]
  refine ⟨fun ⟨hc_pos, hjump⟩ ↦ ?_,
    fun ⟨i, hc_pos, hjump_i⟩ ↦ ⟨hc_pos, fun c' hc'0 hc'_lt hEq ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hex : ∀ i : ι, ∃ c_i : ℝ, 0 ≤ c_i ∧ c_i < c ∧
        (I.ideal (U i)).testIdeal p c_i = (I.ideal (U i)).testIdeal p c :=
      fun i ↦ hno i hc_pos
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · have htop : Y.testIdeal p I 0 = Y.testIdeal p I c :=
        IdealSheafData.ext_of_iSup_eq_top U hcov fun i ↦ hEmpty.elim i
      exact hjump 0 le_rfl hc_pos htop
    · choose c_i hc_i0 hc_ilt hc_ieq using hex
      let _ : Fintype ι := Fintype.ofFinite ι
      obtain ⟨i₀, -, hc'_ge⟩ := Finset.exists_max_image Finset.univ c_i Finset.univ_nonempty
      refine hjump (c_i i₀) (hc_i0 i₀) (hc_ilt i₀) ?_
      refine IdealSheafData.ext_of_iSup_eq_top U hcov fun i ↦ ?_
      rw [ideal_testIdeal_eq ⟨‹_›, hYU⟩ I _ (U i), ideal_testIdeal_eq ⟨‹_›, hYU⟩ I _ (U i)]
      exact le_antisymm
        (((I.ideal (U i)).testIdeal_anti p (hc'_ge i (Finset.mem_univ i))).trans (hc_ieq i).le)
        ((I.ideal (U i)).testIdeal_anti p (hc_ilt i₀).le)
  · have hEq_U := congrArg (fun J : Y.IdealSheafData ↦ J.ideal (U i)) hEq
    rw [ideal_testIdeal_eq ⟨‹_›, hYU⟩ I c' (U i), ideal_testIdeal_eq ⟨‹_›, hYU⟩ I c (U i)] at hEq_U
    exact hjump_i c' hc'0 hc'_lt hEq_U

private lemma exists_finite_affineOpens_iSup_eq_top (Y : Scheme.{u}) [CompactSpace Y] :
    ∃ s : Finset Y.affineOpens, ⨆ i : s, (i.1 : TopologicalSpace.Opens Y) = ⊤ := by
  classical
  have hcov_all : (⋃ U : Y.affineOpens, (U.1 : Set Y)) = Set.univ := by
    simpa only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top] using
      congrArg SetLike.coe (iSup_affineOpens_eq_top Y)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : Y.affineOpens ↦ (U.1 : Set Y)) (fun U ↦ U.1.2) hcov_all.ge
  refine ⟨s, ?_⟩
  rw [← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_iSup,
    TopologicalSpace.Opens.coe_top, Set.eq_univ_iff_forall]
  intro y
  obtain ⟨U, hUs, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact Set.mem_iUnion.mpr ⟨⟨U, hUs⟩, hyU⟩

/-- **Right-continuity of scheme-level test ideals**: on any quasi-compact scheme `Y` satisfying
`Y.IsFFiniteRegularOfChar p`, for every `I : Y.IdealSheafData` whose affine chart ideals have zero
annihilator and every `c ≥ 0`, `Y.testIdeal p I` is constant on `[c, c + ε)` for some `ε > 0`. -/
theorem exists_Ico_testIdeal_eq {p : ℕ} {Y : Scheme.{u}} [CompactSpace Y]
    (hY : Y.IsFFiniteRegularOfChar p) {I : Y.IdealSheafData}
    (hann : ∀ U : Y.affineOpens, ((I.ideal U : Submodule Γ(Y, U.1) Γ(Y, U.1)).annihilator = ⊥))
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c' ∈ Set.Ico c (c + ε), Y.testIdeal p I c' = Y.testIdeal p I c := by
  classical
  obtain ⟨_, hYU⟩ := hY
  obtain ⟨s, hcov⟩ := exists_finite_affineOpens_iSup_eq_top Y
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · refine ⟨1, zero_lt_one, fun c' _ ↦ ?_⟩
    exact IdealSheafData.ext_of_iSup_eq_top (fun i : (∅ : Finset Y.affineOpens) ↦ i.1) hcov
      fun i ↦ (Finset.notMem_empty i.1 i.2).elim
  · have hex : ∀ i : s, ∃ ε_i : ℝ, 0 < ε_i ∧ ∀ c' ∈ Set.Ico c (c + ε_i),
        (I.ideal i.1).testIdeal p c' = (I.ideal i.1).testIdeal p c := fun i ↦ by
      rcases Set.eq_empty_or_nonempty (i.1.1 : Set Y) with hemp | hne_i
      · have hemp' : i.1.1 = ⊥ := TopologicalSpace.Opens.coe_inj.mp hemp
        have hsub : Subsingleton Γ(Y, i.1.1) := by
          rw [hemp']
          exact CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
        exact ⟨1, zero_lt_one, fun c' _ ↦ Ideal.ext fun x ↦ by simp [Subsingleton.elim x 0]⟩
      · obtain ⟨_, _, hflat, hfin⟩ := hYU i.1 hne_i
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · obtain ⟨δ, hδ_pos, hδ_eq⟩ := Ideal.exists_gt_testIdeal_zero_eq_top p hflat hfin (hann i.1)
          refine ⟨δ, hδ_pos, fun c' hc' ↦ ?_⟩
          rw [zero_add] at hc'
          rw [hδ_eq c' hc'.2.le, (I.ideal i.1).testIdeal_zero (Fact.out : p.Prime).ne_zero]
        · obtain ⟨δ, hδ_pos, hδ_eq⟩ :=
            Ideal.exists_gt_testIdeal_eq_of_pos p hflat hfin (I.ideal i.1) hc_pos
          exact ⟨δ, hδ_pos, fun c' hc' ↦ hδ_eq c' ⟨hc'.1, hc'.2.le⟩⟩
    choose ε_i hε_pos hε_eq using hex
    have hne_att : s.attach.Nonempty := Finset.attach_nonempty_iff.mpr hs_ne
    obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image s.attach ε_i hne_att
    refine ⟨ε_i i₀, hε_pos i₀, fun c' hc' ↦ ?_⟩
    refine IdealSheafData.ext_of_iSup_eq_top (fun i : s ↦ i.1) hcov fun i ↦ ?_
    rw [ideal_testIdeal_eq ⟨‹_›, hYU⟩ I c' i.1, ideal_testIdeal_eq ⟨‹_›, hYU⟩ I c i.1]
    exact hε_eq i c' ⟨hc'.1, hc'.2.trans_le (add_le_add_right (hmin i (Finset.mem_attach _ i)) c)⟩

/-- **Existence of an $F$-jumping number in `(c₁, c₂]` from a test-ideal jump**: on a quasi-compact
scheme `Y` satisfying `Y.IsFFiniteRegularOfChar p`, if every affine chart ideal has zero
annihilator, `0 ≤ c₁ < c₂`, and `Y.testIdeal p I c₁ ≠ Y.testIdeal p I c₂`, then there exists
`μ ∈ Y.fJumpingNumbers p I` with `c₁ < μ ∧ μ ≤ c₂`. -/
theorem exists_mem_fJumpingNumbers_Ioc_of_testIdeal_ne {p : ℕ} {Y : Scheme.{u}} [CompactSpace Y]
    (hY : Y.IsFFiniteRegularOfChar p) {I : Y.IdealSheafData}
    (hann : ∀ U : Y.affineOpens, ((I.ideal U : Submodule Γ(Y, U.1) Γ(Y, U.1)).annihilator = ⊥))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) (hne : Y.testIdeal p I c₁ ≠ Y.testIdeal p I c₂) :
    ∃ μ ∈ Y.fJumpingNumbers p I, c₁ < μ ∧ μ ≤ c₂ := by
  let S : Set ℝ := {x ∈ Set.Icc c₁ c₂ | Y.testIdeal p I x = Y.testIdeal p I c₁}
  have hc₁_mem : c₁ ∈ S := ⟨⟨le_rfl, hlt.le⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨c₂, fun x hx ↦ hx.1.2⟩
  let μ : ℝ := sSup S
  have hμ_le : μ ≤ c₂ := csSup_le ⟨c₁, hc₁_mem⟩ fun x hx ↦ hx.1.2
  obtain ⟨ε₁, hε₁_pos, hε₁_eq⟩ := Y.exists_Ico_testIdeal_eq hY hann hc₁
  let x₁ : ℝ := min c₂ (c₁ + ε₁ / 2)
  have hx₁_gt : c₁ < x₁ := lt_min hlt (by linarith)
  have hx₁_le : x₁ ≤ c₂ := min_le_left _ _
  have hx₁_mem : x₁ ∈ S :=
    ⟨⟨hx₁_gt.le, hx₁_le⟩, hε₁_eq x₁ ⟨hx₁_gt.le, (min_le_right _ _).trans_lt (by linarith)⟩⟩
  have hc₁_lt_μ : c₁ < μ := hx₁_gt.trans_le (le_csSup hS_bdd hx₁_mem)
  have hμ_ne : Y.testIdeal p I μ ≠ Y.testIdeal p I c₁ := by
    intro hEq
    rcases eq_or_lt_of_le hμ_le with hμ_eq_c₂ | hμ_lt_c₂
    · rw [hμ_eq_c₂] at hEq
      exact hne hEq.symm
    · obtain ⟨δ, hδ_pos, hδ_eq⟩ := Y.exists_Ico_testIdeal_eq hY hann (hc₁.trans_lt hc₁_lt_μ).le
      let y : ℝ := min c₂ (μ + δ / 2)
      have hy_gt : μ < y := lt_min hμ_lt_c₂ (by linarith)
      have hy_lt : y < μ + δ := (min_le_right _ _).trans_lt (by linarith)
      have hy_mem : y ∈ S := ⟨⟨(hc₁_lt_μ.trans hy_gt).le, min_le_left _ _⟩,
        (hδ_eq y ⟨hy_gt.le, hy_lt⟩).trans hEq⟩
      exact not_lt_of_ge (le_csSup hS_bdd hy_mem) hy_gt
  refine ⟨μ, ⟨hc₁.trans_lt hc₁_lt_μ, fun c' hc'0 hc'_lt ↦ ?_⟩, hc₁_lt_μ, hμ_le⟩
  by_cases h_le : c' ≤ c₁
  · intro hEq
    apply hμ_ne
    exact le_antisymm (Y.testIdeal_anti p I hc₁_lt_μ.le)
      ((Y.testIdeal_anti p I h_le).trans hEq.le)
  · have hc'_gt : c₁ < c' := not_le.mp h_le
    obtain ⟨s, hsS, hc'_lt_s⟩ := (lt_csSup_iff hS_bdd ⟨c₁, hc₁_mem⟩).mp hc'_lt
    have hc'_eq : Y.testIdeal p I c' = Y.testIdeal p I c₁ :=
      le_antisymm (Y.testIdeal_anti p I hc'_gt.le)
        (hsS.2 ▸ Y.testIdeal_anti p I hc'_lt_s.le)
    rw [hc'_eq]
    exact hμ_ne.symm

/-- **Upper bound on `Scheme.fPureThreshold` from `testIdeal ≠ ⊤`**: if `Y` is quasi-compact,
`Y.IsFFiniteRegularOfChar p`, every affine chart ideal has zero annihilator, and
`Y.testIdeal p I c ≠ ⊤`, then `Y.fPureThreshold p I ≤ c`. -/
theorem fPureThreshold_le_of_testIdeal_ne_top {p : ℕ} {Y : Scheme.{u}} [CompactSpace Y]
    (hY : Y.IsFFiniteRegularOfChar p) {I : Y.IdealSheafData}
    (hann : ∀ U : Y.affineOpens, ((I.ideal U : Submodule Γ(Y, U.1) Γ(Y, U.1)).annihilator = ⊥))
    {c : ℝ} (hne : Y.testIdeal p I c ≠ ⊤) :
    Y.fPureThreshold p I ≤ c := by
  classical
  obtain ⟨_, hYU⟩ := hY
  obtain ⟨s, hcov⟩ := exists_finite_affineOpens_iSup_eq_top Y
  have hex_U : ∃ i : s, (I.ideal i.1).testIdeal p c ≠ ⊤ := by
    by_contra hall
    push Not at hall
    refine hne (IdealSheafData.ext_of_iSup_eq_top (fun i : s ↦ i.1) hcov fun i ↦ ?_)
    rw [ideal_testIdeal_eq ⟨‹_›, hYU⟩ I c i.1, hall i, IdealSheafData.ideal_top]
    rfl
  obtain ⟨i, hi_ne⟩ := hex_U
  have hne_i : (i.1.1 : Set Y).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hemp' : i.1.1 = ⊥ := TopologicalSpace.Opens.coe_inj.mp hemp
    have hsub : Subsingleton Γ(Y, i.1.1) := by
      rw [hemp']
      exact CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
    exact hi_ne (Ideal.ext fun x ↦ by simp [Subsingleton.elim x 0])
  obtain ⟨_, _, hflat, hfin⟩ := hYU i.1 hne_i
  have hI_ne : I.ideal i.1 ≠ ⊤ := fun htop ↦
    hi_ne (by rw [htop]; exact Ideal.testIdeal_top (Fact.out : p.Prime).ne_zero c)
  have hfpt_le : (I.ideal i.1).fPureThreshold p ≤ c :=
    (Ideal.fPureThreshold_le_iff_testIdeal_ne_top p hflat hfin (hann i.1) hI_ne).mpr hi_ne
  have hfpt_mem : (I.ideal i.1).fPureThreshold p ∈ Y.fJumpingNumbers p I := by
    rw [Y.fJumpingNumbers_eq_iUnion_of_iSup_eq_top ⟨‹_›, hYU⟩ (fun j : s ↦ j.1) hcov I]
    exact Set.mem_iUnion.mpr
      ⟨i, Ideal.fPureThreshold_mem_fJumpingNumbers p hflat hfin (hann i.1) hI_ne⟩
  exact (csInf_le ⟨0, fun x hx ↦ ((Y.mem_fJumpingNumbers_iff p I x).mp hx).1.le⟩ hfpt_mem).trans
    hfpt_le

/-- **Lower bound on `Scheme.fPureThreshold` from `testIdeal = ⊤`**: if `Y` is quasi-compact,
`Y.IsFFiniteRegularOfChar p`, every affine chart ideal has zero annihilator, `I ≠ ⊤`, and
`Y.testIdeal p I c = ⊤`, then `c ≤ Y.fPureThreshold p I`. -/
theorem le_fPureThreshold_of_testIdeal_eq_top {p : ℕ} {Y : Scheme.{u}} [CompactSpace Y]
    (hY : Y.IsFFiniteRegularOfChar p) {I : Y.IdealSheafData} (hI_ne : I ≠ ⊤)
    (hann : ∀ U : Y.affineOpens, ((I.ideal U : Submodule Γ(Y, U.1) Γ(Y, U.1)).annihilator = ⊥))
    {c : ℝ} (htop : Y.testIdeal p I c = ⊤) :
    c ≤ Y.fPureThreshold p I := by
  classical
  obtain ⟨_, hYU⟩ := hY
  obtain ⟨s, hcov⟩ := exists_finite_affineOpens_iSup_eq_top Y
  have hex_U : ∃ i : s, I.ideal i.1 ≠ ⊤ := by
    by_contra hall
    push Not at hall
    exact hI_ne (IdealSheafData.ext_of_iSup_eq_top (fun i : s ↦ i.1) hcov fun i ↦
      (hall i).trans (congrFun IdealSheafData.ideal_top i.1).symm)
  obtain ⟨i₀, hi₀_ne⟩ := hex_U
  have hne_i₀ : (i₀.1.1 : Set Y).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hemp' : i₀.1.1 = ⊥ := TopologicalSpace.Opens.coe_inj.mp hemp
    have hsub : Subsingleton Γ(Y, i₀.1.1) := by
      rw [hemp']
      exact CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
    exact hi₀_ne (Ideal.ext fun x ↦ by simp [Subsingleton.elim x 0])
  obtain ⟨_, _, hflat₀, hfin₀⟩ := hYU i₀.1 hne_i₀
  have hne_set : (Y.fJumpingNumbers p I).Nonempty := by
    refine ⟨(I.ideal i₀.1).fPureThreshold p, ?_⟩
    rw [Y.fJumpingNumbers_eq_iUnion_of_iSup_eq_top ⟨‹_›, hYU⟩ (fun j : s ↦ j.1) hcov I]
    exact Set.mem_iUnion.mpr
      ⟨i₀, Ideal.fPureThreshold_mem_fJumpingNumbers p hflat₀ hfin₀ (hann i₀.1) hi₀_ne⟩
  refine le_csInf hne_set fun x hx ↦ ?_
  obtain ⟨hx_pos, hx_jump⟩ := (Y.mem_fJumpingNumbers_iff p I x).mp hx
  by_contra hlt
  have hx_le : x ≤ c := (not_le.mp hlt).le
  have hx_top : Y.testIdeal p I x = ⊤ := top_le_iff.mp (htop ▸ Y.testIdeal_anti p I hx_le)
  have h0_top : Y.testIdeal p I 0 = ⊤ :=
    Y.testIdeal_of_nonpos (Fact.out : p.Prime).ne_zero I le_rfl
  exact hx_jump 0 le_rfl hx_pos (h0_top.trans hx_top.symm)

/-- **Non-vacuity witness for `IsFFiniteRegularOfChar` under standard Lean axioms**: for every prime
`p`, the affine point scheme `Spec (.of (ZMod p))` satisfies `IsFFiniteRegularOfChar p`. -/
theorem spec_zmod_isFFiniteRegularOfChar (p : ℕ) [hp : Fact p.Prime] :
    (Spec (.of (ZMod p))).IsFFiniteRegularOfChar p := by
  refine ⟨hp, fun U hU ↦ ?_⟩
  have hz_unit : ∀ z : ZMod p, z ≠ 0 → IsUnit z := fun z hz0 ↦ by
    have hcop : Nat.Coprime z.val p := (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ hz0 <| by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff z.val p).mpr hdvd).symm
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime z.val p).mpr hcop
    have hzu : (u : ZMod p) = z := by simpa only [ZMod.natCast_zmod_val] using hu
    exact hzu ▸ u.isUnit
  have hbot_max : (⊥ : Ideal (ZMod p)).IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨by simp, fun J x _ hx_bot hxJ ↦ ?_⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ hx_bot (h0 ▸ Ideal.zero_mem ⊥)
    exact J.eq_top_iff_one.mp (J.eq_top_of_isUnit_mem hxJ (hz_unit x hx_ne))
  have htop : U.1 = ⊤ := by
    obtain ⟨x, hx⟩ := hU
    have hle : ⊤ ≤ U.1 := fun y _ ↦ by
      have hy0 : y.asIdeal = ⊥ := (Ideal.IsMaximal.eq_of_le hbot_max y.isPrime.ne_top bot_le).symm
      have hx0 : x.asIdeal = ⊥ := (Ideal.IsMaximal.eq_of_le hbot_max x.isPrime.ne_top bot_le).symm
      have hyx : y = x := PrimeSpectrum.ext (hy0.trans hx0.symm)
      exact hyx ▸ hx
    exact top_le_iff.mp hle
  obtain ⟨U1, hU1⟩ := U
  dsimp only at htop ⊢
  subst htop
  let R := ↥Γ(Spec (.of (ZMod p)), ⊤)
  let e : ZMod p ≃+* R := (Scheme.ΓSpecIso (.of (ZMod p))).symm.commRingCatIsoToRingEquiv
  have hnoeth : IsNoetherianRing R := isNoetherianRing_of_ringEquiv (ZMod p) e
  have _ : Nontrivial R := ⟨⟨e 0, e 1, fun h ↦ zero_ne_one (e.injective h)⟩⟩
  have hchar : CharP R p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
    rw [← map_natCast e.toRingHom p, CharP.cast_eq_zero, map_zero]
  have _ : ExpChar R p := .prime hp.out
  have hbij : Function.Bijective (_root_.frobenius R p) := by
    have hinj : Function.Injective (_root_.frobenius R p) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      rw [frobenius_def] at hx
      have hx0 : (e.symm x) ^ p = 0 := e.injective <| by
        simpa only [map_pow, RingEquiv.apply_symm_apply, map_zero] using hx
      have he0 : e.symm x = 0 := by
        by_contra hz0
        exact ((hz_unit (e.symm x) hz0).pow p).ne_zero hx0
      simpa only [RingEquiv.apply_symm_apply, map_zero] using congrArg e he0
    have _ : Finite R := Finite.of_equiv (ZMod p) e.toEquiv
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hflat : (_root_.frobenius R p).Flat := by
    let _ : Algebra R R := (_root_.frobenius R p).toAlgebra
    exact RingHom.Flat.of_bijective hbij
  have hfin : (_root_.frobenius R p).Finite :=
    RingHom.Finite.of_surjective (_root_.frobenius R p) hbij.2
  exact ⟨hnoeth, hchar, hflat, hfin⟩

end AlgebraicGeometry.Scheme

end
