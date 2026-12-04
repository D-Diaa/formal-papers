/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.BivariateShift
public import Mathlib.LinearAlgebra.Projectivization.Basic
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.RingTheory.MvPolynomial.CompositePolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Projective Hilbert Functions of Finite Point Sets and Davis's Lemma

This module develops the homogeneous vanishing ideal `ptIdeal`, projective Hilbert function
`hilbPt`, and first-difference Hilbert sequence `deltaPt` for finite point sets `S ⊂ ℙ(K^n)` over
an arbitrary field `K`, together with Davis's lemma for finite point sets in `ℙ²(K)`:

* `PaperLib.Projectivization.ptIdeal`, `PaperLib.Projectivization.hilbPt`,
  `PaperLib.Projectivization.deltaPt`: degree-`r` vanishing ideal, Hilbert function, and first
  difference for `S : Finset (ℙ K (Fin n → K))`.
* `PaperLib.Projectivization.hilbPt_le_card`, `PaperLib.Projectivization.hilbPt_eq_card_of_ge`,
  `PaperLib.Projectivization.hilbPt_mono`, `PaperLib.Projectivization.sum_deltaPt_eq_hilbPt`:
  cardinality bound, projective Lagrange interpolation, monotonicity over arbitrary fields, and
  telescoping difference sum.
* `PaperLib.Projectivization.deltaPt_succ_le_of_lt`,
  `PaperLib.Projectivization.deltaPt_eq_zero_imp_hilbPt_eq_card`,
  `PaperLib.Projectivization.deltaPt_le_of_vanishes_hom`: planar Hilbert-difference descent, early
  stabilization, and degree bound on hypersurfaces.
* `PaperLib.Projectivization.davis_common_factor`: Davis's common-divisor lemma over algebraically
  closed fields.
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

open _root_.Projectivization

/-! ### Projective Hilbert functions of finite point sets -/

section PointHilbert

private lemma projMap_rep_eq_smul {n : ℕ} {K : Type*} [Field K]
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (p : ℙ K (Fin n → K)) :
    ∃ a : K, a ≠ 0 ∧
      (Projectivization.map e.toLinearMap e.injective p).rep = a • e p.rep := by
  have heq : Projectivization.mk K (Projectivization.map e.toLinearMap e.injective p).rep
      (Projectivization.rep_ne_zero _) =
      Projectivization.mk K (e p.rep) (by simp [p.rep_ne_zero]) := by
    rw [Projectivization.mk_rep]
    conv_lhs => rw [← Projectivization.mk_rep p]
    exact Projectivization.map_mk e.toLinearMap e.injective p.rep p.rep_ne_zero
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq
  exact ⟨u.1, u.ne_zero, hu.symm⟩

/-- Homogeneous polynomials of degree `r` in `K[X₀, …, X_{n-1}]` vanishing on `S`. -/
noncomputable def ptIdeal {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) : Submodule K (homSub n K r) where
  carrier := { f | ∀ p ∈ S, MvPolynomial.eval p.rep f.1 = 0 }
  add_mem' ha hb p hp := by simp [map_add, ha p hp, hb p hp]
  zero_mem' p _ := by simp
  smul_mem' c f hf p hp := by simp [hf p hp]

lemma mem_ptIdeal_iff {n : ℕ} {K : Type*} [Field K] {S : Finset (ℙ K (Fin n → K))} {r : ℕ}
    {f : homSub n K r} :
    f ∈ ptIdeal S r ↔ ∀ p ∈ S, MvPolynomial.eval p.rep f.1 = 0 := by rfl

/-- Projective Hilbert function `h_S(r) = dim W_r - dim I_S(r)` of `S ⊂ ℙ(K^n)`. -/
@[expose] noncomputable def hilbPt {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) : ℕ :=
  Module.finrank K (homSub n K r) - Module.finrank K (ptIdeal S r)

/-- First difference `Δ_S(r)` of the Hilbert function `hilbPt S`. -/
noncomputable def deltaPt {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) : ℕ → ℕ
  | 0 => hilbPt S 0
  | r + 1 => hilbPt S (r + 1) - hilbPt S r

@[simp]
lemma deltaPt_zero {n : ℕ} {K : Type*} [Field K] (S : Finset (ℙ K (Fin n → K))) :
    deltaPt S 0 = hilbPt S 0 := by rfl

@[simp]
lemma deltaPt_succ {n : ℕ} {K : Type*} [Field K] (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    deltaPt S (r + 1) = hilbPt S (r + 1) - hilbPt S r := by rfl

private noncomputable def evalPtHom {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) : homSub n K r →ₗ[K] (S → K) where
  toFun f p := MvPolynomial.eval p.1.rep f.1
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp

private lemma ker_evalPtHom {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    LinearMap.ker (evalPtHom S r) = ptIdeal S r := by
  ext f
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, mem_ptIdeal_iff, Subtype.forall]
  rfl

private lemma hilbPt_eq_finrank_range {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    hilbPt S r = Module.finrank K (LinearMap.range (evalPtHom S r)) := by
  have hfin : Module.Finite K (homSub n K r) := finite_homSub n K r
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalPtHom S r)
  rw [ker_evalPtHom] at hrn
  rw [hilbPt]
  omega

/-- The projective Hilbert function is bounded above by `#S`. -/
lemma hilbPt_le_card {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) : hilbPt S r ≤ #S := by
  rw [hilbPt_eq_finrank_range]
  calc Module.finrank K (LinearMap.range (evalPtHom S r))
      ≤ Module.finrank K (S → K) := Submodule.finrank_le _
    _ = #S := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private lemma exists_sep_linear_form {n : ℕ} {K : Type*} [Field K]
    {p q : ℙ K (Fin n → K)} (hne : p ≠ q) :
    ∃ ℓ : MvPolynomial (Fin n) K, ℓ.IsHomogeneous 1 ∧
      MvPolynomial.eval q.rep ℓ = 0 ∧ MvPolynomial.eval p.rep ℓ ≠ 0 := by
  have hnot_dep : ∃ i j : Fin n, p.rep i * q.rep j - p.rep j * q.rep i ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp q.rep_ne_zero
    have hsmul : p.rep = (p.rep j₀ * (q.rep j₀)⁻¹) • q.rep := by
      ext i
      have hij := hall i j₀
      have hmul : p.rep i * q.rep j₀ = p.rep j₀ * q.rep i := sub_eq_zero.mp hij
      simp only [Pi.smul_apply, smul_eq_mul]
      calc p.rep i = (p.rep i * q.rep j₀) * (q.rep j₀)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
        _ = (p.rep j₀ * q.rep i) * (q.rep j₀)⁻¹ := by rw [hmul]
        _ = p.rep j₀ * (q.rep j₀)⁻¹ * q.rep i := by ring
    apply hne
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q,
      Projectivization.mk_eq_mk_iff']
    exact ⟨p.rep j₀ * (q.rep j₀)⁻¹, hsmul.symm⟩
  obtain ⟨i, j, hij⟩ := hnot_dep
  refine ⟨MvPolynomial.C (q.rep j) * MvPolynomial.X i -
      MvPolynomial.C (q.rep i) * MvPolynomial.X j, ?_, ?_, ?_⟩
  · have h1 := (MvPolynomial.isHomogeneous_C _ (q.rep j)).mul (MvPolynomial.isHomogeneous_X K i)
    have h2 := (MvPolynomial.isHomogeneous_C _ (q.rep i)).mul (MvPolynomial.isHomogeneous_X K j)
    simpa using h1.sub h2
  · simp; ring
  · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    intro h0; exact hij (by linear_combination h0)

/-- Projective Lagrange interpolation: `hilbPt S r = #S` for every `r ≥ #S`. -/
lemma hilbPt_eq_card_of_ge {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) {r : ℕ} (hr : #S ≤ r) :
    hilbPt S r = #S := by
  classical
  apply le_antisymm (hilbPt_le_card S r)
  rw [hilbPt_eq_finrank_range]
  suffices hsurj : Function.Surjective (evalPtHom S r) by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  intro v
  have hex : ∀ p ∈ S, ∃ f : homSub n K r,
      MvPolynomial.eval p.rep f.1 = 1 ∧
        ∀ q ∈ S, q ≠ p → MvPolynomial.eval q.rep f.1 = 0 := by
    intro p hp
    choose ℓ hℓ_hom hℓ_q hℓ_p using fun q : {x // x ∈ S.erase p} ↦
      exists_sep_linear_form (Ne.symm (Finset.ne_of_mem_erase q.2))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp p.rep_ne_zero
    let prod : MvPolynomial (Fin n) K := ∏ q ∈ (S.erase p).attach, ℓ q
    have hprod_hom : prod.IsHomogeneous (#S - 1) := by
      have hcard : #(S.erase p).attach = #S - 1 := by
        rw [Finset.card_attach, Finset.card_erase_of_mem hp]
      have hsum : ∑ _q ∈ (S.erase p).attach, (1 : ℕ) = #S - 1 := by simp [hcard]
      rw [← hsum]
      exact MvPolynomial.IsHomogeneous.prod _ _ _ fun q _ ↦ hℓ_hom q
    let d_rem : ℕ := r - (#S - 1)
    let f₀ : MvPolynomial (Fin n) K := prod * (MvPolynomial.X i₀) ^ d_rem
    have hf₀_hom : f₀.IsHomogeneous r := by
      have h1 := hprod_hom.mul ((MvPolynomial.isHomogeneous_X K i₀).pow d_rem)
      have hdeg : (#S - 1) + 1 * d_rem = r := by
        have hpos : 1 ≤ #S := Finset.one_le_card.mpr ⟨p, hp⟩
        omega
      rwa [hdeg] at h1
    have hf₀_p : MvPolynomial.eval p.rep f₀ ≠ 0 := by
      simp only [f₀, prod, map_mul, map_prod, map_pow, MvPolynomial.eval_X]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hℓ_p q) (pow_ne_zero _ hi₀)
    let c := (MvPolynomial.eval p.rep f₀)⁻¹
    refine ⟨⟨MvPolynomial.C c * f₀, by
        simpa using (MvPolynomial.isHomogeneous_C _ c).mul hf₀_hom⟩, ?_, ?_⟩
    · simp only [map_mul, MvPolynomial.eval_C, c, inv_mul_cancel₀ hf₀_p]
    · intro q hq hqp
      simp only [map_mul, MvPolynomial.eval_C, f₀, prod, map_prod]
      have hmem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
      have h0 : ∏ x ∈ (S.erase p).attach, MvPolynomial.eval q.rep (ℓ x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_attach _ ⟨q, hmem⟩) (hℓ_q ⟨q, hmem⟩)
      rw [h0, zero_mul, mul_zero]
  choose f hf1 hf0 using fun p : S ↦ hex p.1 p.2
  refine ⟨∑ p : S, v p • f p, funext fun q ↦ ?_⟩
  change MvPolynomial.eval q.1.rep (∑ p : S, v p • f p : homSub n K r).1 = v q
  rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single q]
  · rw [SetLike.val_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.eval_C, hf1 q, mul_one]
  · intro p _ hpq
    rw [SetLike.val_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.eval_C, hf0 p q.1 q.2 (fun h ↦ hpq (Subtype.ext h.symm)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

private lemma exists_forall_notMem_of_ne_top {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] :
    ∀ s : Finset (Submodule K V), (∀ U ∈ s, U ≠ ⊤) →
      ∃ v : V, ∀ U ∈ s, v ∉ U := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro _; exact ⟨0, by simp⟩
  | @insert U s _ ih =>
    intro hne
    obtain ⟨x, hx⟩ := ih fun W hW ↦ hne W (Finset.mem_insert_of_mem hW)
    have hU : U ≠ ⊤ := hne U (Finset.mem_insert_self U s)
    have hex_y : ∃ y : V, y ∉ U := by
      by_contra hall; push Not at hall
      exact hU (eq_top_iff.mpr fun v _ ↦ hall v)
    obtain ⟨y, hy⟩ := hex_y
    by_cases hxU : x ∈ U
    · have hbad : ∀ W ∈ s, ∃ B : Finset K, ∀ c : K, y + c • x ∈ W → c ∈ B := by
        intro W hW
        by_cases hmem : ∃ c₀ : K, y + c₀ • x ∈ W
        · obtain ⟨c₀, hc₀⟩ := hmem
          refine ⟨{c₀}, fun c hc ↦ Finset.mem_singleton.mpr ?_⟩
          by_contra hcc₀
          have hsub : (c - c₀) • x ∈ W := by
            have h1 := W.sub_mem hc hc₀
            simpa [sub_smul] using h1
          have hxW : x ∈ W := by
            have := W.smul_mem (c - c₀)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcc₀), one_smul] at this
          exact hx W hW hxW
        · push Not at hmem
          exact ⟨∅, fun c hc ↦ absurd hc (hmem c)⟩
      choose B hB using fun W : s ↦ hbad W.1 W.2
      let badAll : Finset K := Finset.univ.biUnion B
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badAll
      refine ⟨y + c • x, fun W hW ↦ ?_⟩
      rcases Finset.mem_insert.mp hW with hWU | hWs
      · rw [hWU]
        intro hmem
        have hyU : y ∈ U := by
          have := U.sub_mem hmem (U.smul_mem c hxU)
          simpa using this
        exact hy hyU
      · intro hmem
        exact hc (Finset.mem_biUnion.mpr
          ⟨⟨W, hWs⟩, Finset.mem_univ _, hB ⟨W, hWs⟩ c hmem⟩)
    · exact ⟨x, fun W hW ↦ by
        rcases Finset.mem_insert.mp hW with hWU | hWs
        · rw [hWU]; exact hxU
        · exact hx W hWs⟩

private noncomputable def projBaseChange {n : ℕ} (K L : Type*) [Field K] [Field L]
    [Algebra K L] : ℙ K (Fin n → K) ↪ ℙ L (Fin n → L) where
  toFun p := Projectivization.mk L (fun i ↦ algebraMap K L (p.rep i)) (fun h ↦
    p.rep_ne_zero (funext fun i ↦ (algebraMap K L).injective (by simpa using congrFun h i)))
  inj' p q h := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' L _ _ _ _).mp h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp p.rep_ne_zero
    have hci₀ : c * algebraMap K L (q.rep i₀) = algebraMap K L (p.rep i₀) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i₀
    have hqi₀ : q.rep i₀ ≠ 0 := fun hq0 ↦ by
      rw [hq0, map_zero, mul_zero] at hci₀
      exact hi₀ ((algebraMap K L).injective (by simpa using hci₀.symm))
    let a : K := p.rep i₀ * (q.rep i₀)⁻¹
    have hca : c = algebraMap K L a := by
      have hne : algebraMap K L (q.rep i₀) ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hqi₀
      calc c = c * algebraMap K L (q.rep i₀) * (algebraMap K L (q.rep i₀))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = algebraMap K L (p.rep i₀) * (algebraMap K L (q.rep i₀))⁻¹ := by rw [hci₀]
        _ = algebraMap K L a := by simp [a, map_mul, map_inv₀]
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff']
    refine ⟨a, funext fun i ↦ (algebraMap K L).injective ?_⟩
    have hi := congrFun hc i
    rw [hca] at hi
    simpa [Pi.smul_apply, smul_eq_mul, map_mul] using hi

private lemma projBaseChange_rep_eq_smul {n : ℕ} (K L : Type*) [Field K] [Field L]
    [Algebra K L] (p : ℙ K (Fin n → K)) :
    ∃ c : L, c ≠ 0 ∧
      (projBaseChange K L p).rep = c • (fun i ↦ algebraMap K L (p.rep i)) := by
  have heq : Projectivization.mk L (projBaseChange K L p).rep (Projectivization.rep_ne_zero _) =
      projBaseChange K L p := Projectivization.mk_rep _
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff L _ _ _ _).mp heq
  exact ⟨u.1, u.ne_zero, hu.symm⟩

private lemma linearIndependent_comp_algebraMap {ι α : Type*} (K L : Type*)
    [Field K] [Field L] [Algebra K L] {v : ι → (α → K)}
    (hv : LinearIndependent K v) :
    LinearIndependent L (fun i a ↦ algebraMap K L (v i a)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  let b := Module.Basis.ofVectorSpace K L
  have hrep : b.repr (c i) ≠ 0 := fun h0 ↦ hci (b.repr.injective (by simpa using h0))
  obtain ⟨k, hk⟩ := DFunLike.ne_iff.mp hrep
  let φ : L →ₗ[K] K := b.coord k
  have hφc : φ (c i) ≠ 0 := hk
  have hsum : ∑ j ∈ s, φ (c j) • v j = 0 := by
    ext a
    have ha := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
    have hφ0 : φ (∑ j ∈ s, c j * algebraMap K L (v j a)) = 0 := by rw [ha, map_zero]
    rw [map_sum] at hφ0
    convert hφ0 using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : c j * algebraMap K L (v j a) = v j a • c j := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsm, map_smul, smul_eq_mul, mul_comm]
  exact hφc ((linearIndependent_iff'.mp hv) s (fun j ↦ φ (c j)) hsum i hi)

private lemma eval_map_algebraMap {n : ℕ} {K L : Type*} [CommSemiring K] [CommSemiring L]
    (φ : K →+* L) (v : Fin n → K) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.eval (fun i ↦ φ (v i)) (MvPolynomial.map φ f) = φ (MvPolynomial.eval v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma degree_of_mem_support_hom {n d : ℕ} {K : Type*} [CommSemiring K]
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) {s : Fin n →₀ ℕ} (hs : s ∈ f.support) :
    s.degree = d := by
  by_contra hne
  exact MvPolynomial.mem_support_iff.mp hs
    (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))

private lemma hilbPt_image_projBaseChange {n : ℕ} {K L : Type*} [Field K] [Field L]
    [Algebra K L] [DecidableEq (ℙ L (Fin n → L))]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    hilbPt (S.image (projBaseChange K L)) r = hilbPt S r := by
  classical
  let S' := S.image (projBaseChange K L)
  choose c hc0 hc using fun p : ℙ K (Fin n → K) ↦ projBaseChange_rep_eq_smul K L p
  let back : S' → S := fun q ↦
    ⟨Classical.choose (Finset.mem_image.mp q.2),
      (Classical.choose_spec (Finset.mem_image.mp q.2)).1⟩
  have hback_spec : ∀ q : S', projBaseChange K L (back q).1 = q.1 := fun q ↦
    (Classical.choose_spec (Finset.mem_image.mp q.2)).2
  let eS : S ≃ S' :=
    { toFun := fun p ↦ ⟨projBaseChange K L p.1, Finset.mem_image_of_mem _ p.2⟩
      invFun := back
      left_inv := fun p ↦ Subtype.ext ((projBaseChange K L).injective (hback_spec _))
      right_inv := fun q ↦ Subtype.ext (hback_spec q) }
  let T : (S → L) ≃ₗ[L] (S' → L) :=
    { toFun := fun w q ↦ (c (eS.symm q).1) ^ r * w (eS.symm q)
      invFun := fun w' p ↦ ((c p.1) ^ r)⁻¹ * w' (eS p)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun a _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun w ↦ funext fun p ↦ by
        simp only [Equiv.symm_apply_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero r (hc0 p.1)), one_mul]
      right_inv := fun w' ↦ funext fun q ↦ by
        simp only [Equiv.apply_symm_apply]
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero r (hc0 (eS.symm q).1)), one_mul] }
  have hT_eval : ∀ f : homSub n K r,
      evalPtHom S' r ⟨MvPolynomial.map (algebraMap K L) f.1, f.2.map (algebraMap K L)⟩ =
        T (fun p ↦ algebraMap K L (evalPtHom S r f p)) := fun f ↦ by
    ext q
    have hq_eq : q.1 = projBaseChange K L (eS.symm q).1 := (hback_spec q).symm
    change MvPolynomial.eval q.1.rep (MvPolynomial.map (algebraMap K L) f.1) =
      (c (eS.symm q).1) ^ r * algebraMap K L (MvPolynomial.eval (eS.symm q).1.rep f.1)
    rw [hq_eq, hc (eS.symm q).1, (f.2.map (algebraMap K L)).eval_smul, eval_map_algebraMap]
  let V_K := LinearMap.range (evalPtHom S r)
  let V_L := LinearMap.range (evalPtHom S' r)
  let W : Submodule L (S → L) := V_L.map T.symm.toLinearMap
  let b := Module.finBasis K V_K
  have hb_mem : ∀ i, (fun p ↦ algebraMap K L ((b i).1 p)) ∈ W := by
    intro i; obtain ⟨f, hf⟩ := (b i).2
    refine ⟨evalPtHom S' r ⟨MvPolynomial.map (algebraMap K L) f.1, f.2.map (algebraMap K L)⟩,
      ⟨_, rfl⟩, ?_⟩
    change T.symm (evalPtHom S' r
      ⟨MvPolynomial.map (algebraMap K L) f.1, f.2.map (algebraMap K L)⟩) = _
    rw [hT_eval f, T.symm_apply_apply, hf]
  let bL : Fin (Module.finrank K V_K) → W := fun i ↦ ⟨fun p ↦ algebraMap K L ((b i).1 p), hb_mem i⟩
  have hbL_li : LinearIndependent L bL :=
    (linearIndependent_comp_algebraMap K L
      (b.linearIndependent.map' V_K.subtype V_K.ker_subtype)).of_comp W.subtype
  have hbL_sp : ⊤ ≤ Submodule.span L (Set.range bL) := by
    rintro ⟨y_val, ⟨w', ⟨g, rfl⟩, hy_eq⟩⟩ _
    have hg_hom : g.1.IsHomogeneous r := g.2
    have hsum_w' : ∀ s ∈ g.1.support, ∀ hs : s.degree = r,
        T.symm.toLinearMap (evalPtHom S' r ⟨MvPolynomial.monomial s (1 : L),
          MvPolynomial.isHomogeneous_monomial 1 hs⟩) =
          fun p ↦ algebraMap K L (evalPtHom S r
            ⟨MvPolynomial.monomial s 1, MvPolynomial.isHomogeneous_monomial 1 hs⟩ p) := by
      intro s _ hs
      let m_s : homSub n K r :=
        ⟨MvPolynomial.monomial s 1, MvPolynomial.isHomogeneous_monomial 1 hs⟩
      have hm_eq : (⟨MvPolynomial.map (algebraMap K L) m_s.1,
          m_s.2.map (algebraMap K L)⟩ : homSub n L r) =
          ⟨MvPolynomial.monomial s (1 : L), MvPolynomial.isHomogeneous_monomial 1 hs⟩ :=
        Subtype.ext (by simp [m_s])
      change T.symm (evalPtHom S' r _) = _
      rw [← hm_eq, hT_eval m_s, T.symm_apply_apply]
    have hg_eval : evalPtHom S' r g = ∑ s ∈ g.1.support.attach, g.1.coeff s.1 •
        evalPtHom S' r ⟨MvPolynomial.monomial s.1 (1 : L),
          MvPolynomial.isHomogeneous_monomial 1 (degree_of_mem_support_hom hg_hom s.2)⟩ := by
      ext q; change MvPolynomial.eval q.1.rep g.1 = _
      conv_lhs => rw [g.1.as_sum]
      simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalPtHom, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [← Finset.sum_attach (s := g.1.support)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [MvPolynomial.eval_monomial]
    have hy_span : y_val ∈ Submodule.span L (Set.range fun i p ↦ algebraMap K L ((b i).1 p)) := by
      rw [← hy_eq, hg_eval, map_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      let m_s : homSub n K r :=
        ⟨MvPolynomial.monomial s.1 1,
          MvPolynomial.isHomogeneous_monomial 1 (degree_of_mem_support_hom hg_hom s.2)⟩
      rw [hsum_w' s.1 s.2 (degree_of_mem_support_hom hg_hom s.2)]
      have hm_eq : (⟨evalPtHom S r m_s, ⟨m_s, rfl⟩⟩ : V_K) =
          ∑ i, b.repr ⟨evalPtHom S r m_s, ⟨m_s, rfl⟩⟩ i • b i := (b.sum_repr _).symm
      have hm_fun : (fun p ↦ algebraMap K L (evalPtHom S r m_s p)) =
          ∑ i, algebraMap K L (b.repr ⟨evalPtHom S r m_s, ⟨m_s, rfl⟩⟩ i) •
            (fun p ↦ algebraMap K L ((b i).1 p)) := by
        ext p
        have h1 := congrArg (fun x : V_K ↦ x.1 p) hm_eq
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [h1, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _
      rw [hm_fun]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hy_span ⊢
    obtain ⟨a, ha⟩ := hy_span
    exact ⟨a, Subtype.ext (by simpa [bL] using ha)⟩
  let bW := Module.Basis.mk hbL_li hbL_sp
  have hW_eq : Module.finrank L W = Module.finrank K V_K := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hVL_eq : Module.finrank L V_L = Module.finrank L W := (T.symm.finrank_map_eq V_L).symm
  rw [hilbPt_eq_finrank_range, hilbPt_eq_finrank_range]
  exact hVL_eq.trans hW_eq

private lemma deltaPt_image_projBaseChange {n : ℕ} {K L : Type*} [Field K] [Field L]
    [Algebra K L] [DecidableEq (ℙ L (Fin n → L))]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    deltaPt (S.image (projBaseChange K L)) r = deltaPt S r := by
  cases r with
  | zero => exact hilbPt_image_projBaseChange S 0
  | succ r =>
    simp only [deltaPt]
    rw [hilbPt_image_projBaseChange S (r + 1), hilbPt_image_projBaseChange S r]

private noncomputable def mulVecEquiv {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin M⁻¹) (Matrix.mulVecLin M)
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM])
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM])

private lemma hilbPt_linearSubst {K : Type*} [Field K] [DecidableEq (ℙ K (Fin 3 → K))]
    (M : Matrix (Fin 3) (Fin 3) K) (hM : IsUnit M.det)
    (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) :
    let e := mulVecEquiv M hM
    hilbPt (S.image (Projectivization.map e.toLinearMap e.injective)) r = hilbPt S r := by
  intro e
  let S' := S.image (Projectivization.map e.toLinearMap e.injective)
  let φ : homSub 3 K r →ₗ[K] homSub 3 K r :=
    { toFun := fun f ↦ ⟨MvPolynomial.linearSubst M f.1, f.2.linearSubst M⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  let ψ : homSub 3 K r →ₗ[K] homSub 3 K r :=
    { toFun := fun f ↦ ⟨MvPolynomial.linearSubst M⁻¹ f.1, f.2.linearSubst M⁻¹⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  let eHom : homSub 3 K r ≃ₗ[K] homSub 3 K r :=
    LinearEquiv.ofLinearMap φ ψ
      (LinearMap.ext fun f ↦ Subtype.ext (by
        change MvPolynomial.linearSubst M (MvPolynomial.linearSubst M⁻¹ f.1) = f.1
        rw [← MvPolynomial.linearSubst_mul_apply, Matrix.nonsing_inv_mul M hM,
          MvPolynomial.linearSubst_one]; rfl))
      (LinearMap.ext fun f ↦ Subtype.ext (by
        change MvPolynomial.linearSubst M⁻¹ (MvPolynomial.linearSubst M f.1) = f.1
        rw [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv M hM,
          MvPolynomial.linearSubst_one]; rfl))
  have hmap : (ptIdeal S r).map eHom.toLinearMap = ptIdeal S' r := by
    ext g; simp only [Submodule.mem_map, mem_ptIdeal_iff]; constructor
    · rintro ⟨f, hfS, rfl⟩ p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨a, _, ha⟩ := projMap_rep_eq_smul e p
      have he_eq : M.mulVec (e p.rep) = p.rep := by
        change M.mulVec (M⁻¹.mulVec p.rep) = p.rep
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
      change MvPolynomial.eval _ (MvPolynomial.linearSubst M f.1) = 0
      rw [ha, (f.2.linearSubst M).eval_smul, MvPolynomial.eval_linearSubst,
        he_eq, hfS p hp, mul_zero]
    · intro hg; refine ⟨eHom.symm g, fun p hp ↦ ?_, eHom.apply_symm_apply g⟩
      obtain ⟨a, ha0, ha⟩ := projMap_rep_eq_smul e p
      have h0 := hg _ (Finset.mem_image_of_mem _ hp)
      rw [ha, g.2.eval_smul] at h0
      have h1 : MvPolynomial.eval (e p.rep) g.1 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ha0)
      change MvPolynomial.eval p.rep (MvPolynomial.linearSubst M⁻¹ g.1) = 0
      rwa [MvPolynomial.eval_linearSubst]
  have hdim : Module.finrank K (ptIdeal S' r) = Module.finrank K (ptIdeal S r) := by
    rw [← hmap, finrank_map_of_inj eHom.injective]
  change hilbPt S' r = hilbPt S r; rw [hilbPt, hilbPt, hdim]

private lemma deltaPt_linearSubst {K : Type*} [Field K] [DecidableEq (ℙ K (Fin 3 → K))]
    (M : Matrix (Fin 3) (Fin 3) K) (hM : IsUnit M.det)
    (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) :
    let e := mulVecEquiv M hM
    deltaPt (S.image (Projectivization.map e.toLinearMap e.injective)) r = deltaPt S r := by
  intro e
  cases r with
  | zero => exact hilbPt_linearSubst M hM S 0
  | succ r =>
    simp only [deltaPt]
    rw [hilbPt_linearSubst M hM S (r + 1), hilbPt_linearSubst M hM S r]

private lemma aeval_poly_mv {n : ℕ} {K : Type*} [Field K]
    (t : K) (v : Fin n → Polynomial K) (F : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval v F).eval t = MvPolynomial.eval (fun i ↦ (v i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Given a finite set `B ⊂ ℙ²(K)` and a nonzero polynomial `F ∈ K[X₀, X₁, X₂]` over an
algebraically closed field `K`, there exists `M ∈ GL₃(K)` such that `y₂ = 0` avoids `B` and
`dropLast (linearSubst M F) ≠ 0`. -/
private lemma exists_good_coord_three {K : Type*} [Field K] [IsAlgClosed K]
    (B : Finset (ℙ K (Fin 3 → K))) {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, IsUnit M.det ∧
      (∀ p ∈ B, (M⁻¹.mulVec p.rep) 2 ≠ 0) ∧
      dropLast (MvPolynomial.linearSubst M F) ≠ 0 := by
  classical
  have hXF : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) * F ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 1) hF
  have hex_a : ∃ a : Fin 3 → K, a 1 ≠ 0 ∧ MvPolynomial.eval a F ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hXF
    refine MvPolynomial.funext fun a ↦ ?_
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases h1 : a 1 = 0
    · rw [h1, zero_mul]
    · rw [hall a h1, mul_zero]
  obtain ⟨a, ha1, haF⟩ := hex_a
  let vF : Fin 3 → Polynomial K :=
    ![-(Polynomial.C (a 1)) * Polynomial.X - (Polynomial.C (a 2)) * Polynomial.X ^ 2,
      Polynomial.C (a 1), Polynomial.C (a 2)]
  let qF : Polynomial K := MvPolynomial.aeval vF F
  have hqF_ne : qF ≠ 0 := by
    let rP : Polynomial K :=
      -(Polynomial.C (a 2)) * Polynomial.X ^ 2 - (Polynomial.C (a 1)) * Polynomial.X -
        Polynomial.C (a 0)
    have hrP_deg : rP.degree ≠ 0 := by
      intro hdeg0
      have hc1 : rP.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg0.le; omega)
      have hc1' : rP.coeff 1 = -a 1 := by
        simp [rP, Polynomial.coeff_X, Polynomial.coeff_C, pow_two]
      exact ha1 (neg_eq_zero.mp (hc1' ▸ hc1))
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root rP hrP_deg
    have ht₀_eq : -(a 1) * t₀ - (a 2) * t₀ ^ 2 = a 0 := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C] at ht₀
      linear_combination ht₀
    intro h0
    have hev : qF.eval t₀ = MvPolynomial.eval a F := by
      rw [aeval_poly_mv]
      have hv : (fun i : Fin 3 ↦ (vF i).eval t₀) = a := by
        ext i; fin_cases i
        · simpa [vF] using ht₀_eq
        · simp [vF]
        · simp [vF]
      rw [hv]
    rw [h0, Polynomial.eval_zero] at hev
    exact haF hev.symm
  let pB : Polynomial K := ∏ p ∈ B,
    (Polynomial.C (p.rep 0) + Polynomial.C (p.rep 1) * Polynomial.X +
      Polynomial.C (p.rep 2) * Polynomial.X ^ 2)
  have hpB_ne : pB ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ p.rep_ne_zero ?_
    ext i; fin_cases i
    · have := congrArg (fun f : Polynomial K ↦ f.coeff 0) h0
      simpa [Polynomial.coeff_X, Polynomial.coeff_C, pow_two] using this
    · have := congrArg (fun f : Polynomial K ↦ f.coeff 1) h0
      simpa [Polynomial.coeff_X, Polynomial.coeff_C, pow_two] using this
    · have := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
      simpa [Polynomial.coeff_X, Polynomial.coeff_C, pow_two] using this
  have hprod_ne : pB * qF ≠ 0 := mul_ne_zero hpB_ne hqF_ne
  obtain ⟨t, ht⟩ : ∃ t : K, (pB * qF).eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Set.univ ⊆ ((pB * qF).roots.toFinset : Set K) := fun x _ ↦ by
      simp [Polynomial.mem_roots hprod_ne, hall x]
    exact Set.infinite_univ (((pB * qF).roots.toFinset.finite_toSet).subset hsub)
  let M : Matrix (Fin 3) (Fin 3) K := ![![-t, -(t ^ 2), 1], ![1, 0, 0], ![0, 1, 0]]
  let N : Matrix (Fin 3) (Fin 3) K := ![![0, 1, 0], ![0, 0, 1], ![1, t, t ^ 2]]
  have hNM : N * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [N, M]
  have hMunit : IsUnit M.det := by
    rw [Matrix.det_fin_three]; simp [M]
  have hMinv : M⁻¹ = N := by
    calc M⁻¹ = (N * M) * M⁻¹ := by rw [hNM, one_mul]
      _ = N * (M * M⁻¹) := Matrix.mul_assoc _ _ _
      _ = N := by rw [Matrix.mul_nonsing_inv M hMunit, mul_one]
  refine ⟨M, hMunit, ?_, ?_⟩
  · intro p hp
    rw [hMinv]
    have hp_ne : (Polynomial.C (p.rep 0) + Polynomial.C (p.rep 1) * Polynomial.X +
        Polynomial.C (p.rep 2) * Polynomial.X ^ 2).eval t ≠ 0 := by
      have h1 : pB.eval t ≠ 0 :=
        left_ne_zero_of_mul (by rw [← Polynomial.eval_mul]; exact ht)
      change Polynomial.evalRingHom t pB ≠ 0 at h1
      rw [map_prod] at h1
      exact Finset.prod_ne_zero_iff.mp h1 p hp
    convert hp_ne using 1
    simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · intro h0
    have hq_ne : qF.eval t ≠ 0 :=
      right_ne_zero_of_mul (by rw [← Polynomial.eval_mul]; exact ht)
    have hev : MvPolynomial.eval ![a 1, a 2] (dropLast (MvPolynomial.linearSubst M F)) =
        qF.eval t := by
      rw [eval_dropLast, MvPolynomial.eval_linearSubst, aeval_poly_mv]
      have hv : M.mulVec (Fin.snoc (α := fun _ ↦ K) ![a 1, a 2] 0) =
          fun i ↦ (vF i).eval t := by
        ext i; fin_cases i
        · simp [M, vF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        · simp [M, vF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · simp [M, vF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hv]
    rw [h0, map_zero] at hev
    exact hq_ne hev.symm

/-- Image of `ptIdeal S r` under `dropLastHom 2 K r`. -/
private noncomputable def ptDropIdeal {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) : Submodule K (homSub 2 K r) :=
  (ptIdeal S r).map (dropLastHom 2 K r)

private lemma finrank_ptIdeal_succ_of_avoid {K : Type*} [Field K]
    {S : Finset (ℙ K (Fin 3 → K))} (havoid : ∀ p ∈ S, p.rep 2 ≠ 0) (r : ℕ) :
    Module.finrank K (ptIdeal S (r + 1)) =
      Module.finrank K (ptDropIdeal S (r + 1)) + Module.finrank K (ptIdeal S r) := by
  have hfin1 : Module.Finite K (homSub 3 K (r + 1)) := finite_homSub 3 K (r + 1)
  have hfin0 : Module.Finite K (homSub 3 K r) := finite_homSub 3 K r
  let φ : ptIdeal S (r + 1) →ₗ[K] homSub 2 K (r + 1) :=
    (dropLastHom 2 K (r + 1)).comp (ptIdeal S (r + 1)).subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = ptDropIdeal S (r + 1) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  let ψ : ptIdeal S r →ₗ[K] LinearMap.ker φ :=
    { toFun := fun f ↦
        ⟨⟨mulLastHom 2 K r f.1, by
            intro p hp
            rw [mulLastHom_apply, map_mul, f.2 p hp, mul_zero]⟩,
          Subtype.ext (by
            change (dropLastHom 2 K (r + 1) (mulLastHom 2 K r f.1)).1 = 0
            rw [dropLastHom_apply, mulLastHom_apply, map_mul, dropLast_X_last, zero_mul])⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (map_smul _ c _)) }
  have hψ_inj : Function.Injective ψ := fun a b hab ↦
    Subtype.ext (mulLastHom_injective 2 K r (congrArg (fun x ↦ x.1.1) hab))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨⟨f, hfS⟩, hfker⟩
    have hfmem : f ∈ LinearMap.ker (dropLastHom 2 K (r + 1)) := hfker
    rw [← range_mulLastHom_eq_ker_dropLastHom] at hfmem
    obtain ⟨g, hgf⟩ := hfmem
    have hgS : g ∈ ptIdeal S r := by
      intro p hp
      have h0 := hfS p hp
      rw [← hgf, mulLastHom_apply, map_mul, MvPolynomial.eval_X] at h0
      exact (mul_eq_zero.mp h0).resolve_left (havoid p hp)
    exact ⟨⟨g, hgS⟩, Subtype.ext (Subtype.ext hgf)⟩
  have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K (ptIdeal S r) :=
    (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq.symm
  rw [hrange, hker] at hrn
  omega

private lemma isHomogeneous_rename_castSucc {m d : ℕ} {K : Type*} [Field K]
    {q : MvPolynomial (Fin m) K} (hq : q.IsHomogeneous d) :
    (MvPolynomial.rename Fin.castSucc q).IsHomogeneous d := by
  classical
  rw [q.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  change (s.mapDomain Fin.castSucc).sum (fun _ n ↦ n) = d
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact degree_of_mem_support_hom hq hs

private lemma deltaPt_eq_sub_finrank_dropLast {K : Type*} [Field K]
    {S : Finset (ℙ K (Fin 3 → K))} (havoid : ∀ p ∈ S, p.rep 2 ≠ 0) (r : ℕ) :
    deltaPt S r = (r + 1) - Module.finrank K (ptDropIdeal S r) := by
  have hfin_r : Module.Finite K (homSub 3 K r) := finite_homSub 3 K r
  have hfin_2 : Module.Finite K (homSub 2 K r) := finite_homSub 2 K r
  cases r with
  | zero =>
    have hinj : Function.Injective (dropLastHom 2 K 0) := by
      intro a b hab
      apply Subtype.ext
      have hsub : dropLast (a.1 - b.1) = 0 := by
        rw [map_sub, ← dropLastHom_apply, ← dropLastHom_apply, hab, sub_self]
      obtain ⟨q, hq⟩ := (dropLast_eq_zero_iff_X_dvd _).mp hsub
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq; exact sub_eq_zero.mp hq
      · exfalso
        have hne : a.1 - b.1 ≠ 0 := by rw [hq]; exact mul_ne_zero (MvPolynomial.X_ne_zero _) hq0
        have hdeg := MvPolynomial.totalDegree_mul_of_isDomain
          (MvPolynomial.X_ne_zero (Fin.last 2)) hq0
        rw [← hq, (a.2.sub b.2).totalDegree hne, MvPolynomial.totalDegree_X] at hdeg
        omega
    have hW0 : Module.finrank K (homSub 3 K 0) = 1 := by
      have hsurj : Function.Surjective (dropLastHom 2 K 0) := fun q ↦
        ⟨⟨MvPolynomial.rename Fin.castSucc q.1, isHomogeneous_rename_castSucc q.2⟩,
          Subtype.ext (by rw [dropLastHom_apply, dropLast_rename_castSucc])⟩
      exact (LinearEquiv.ofBijective (dropLastHom 2 K 0) ⟨hinj, hsurj⟩).finrank_eq.trans
        (finrank_homSub_two K 0)
    have hdim0 : Module.finrank K (ptDropIdeal S 0) = Module.finrank K (ptIdeal S 0) :=
      finrank_map_of_inj hinj (ptIdeal S 0)
    simp only [deltaPt, hilbPt, hW0, hdim0]
  | succ r =>
    have hfin_prev : Module.Finite K (homSub 3 K r) := finite_homSub 3 K r
    have hstep := finrank_homSub_succ 2 K r
    change Module.finrank K (homSub 3 K (r + 1)) =
      Module.finrank K (homSub 3 K r) + Module.finrank K (homSub 2 K (r + 1)) at hstep
    have hdrop := finrank_ptIdeal_succ_of_avoid havoid r
    have h2 : Module.finrank K (homSub 2 K (r + 1)) = r + 2 := finrank_homSub_two K (r + 1)
    have hle_drop : Module.finrank K (ptDropIdeal S (r + 1)) ≤ r + 2 :=
      h2 ▸ Submodule.finrank_le _
    have hle_prev : Module.finrank K (ptIdeal S r) ≤ Module.finrank K (homSub 3 K r) :=
      Submodule.finrank_le _
    simp only [deltaPt, hilbPt]
    omega

private lemma shiftSum_ptDropIdeal_le {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) :
    shiftSum (ptDropIdeal S r) ≤ ptDropIdeal S (r + 1) := by
  rw [shiftSum_eq]
  refine sup_le ?_ ?_
  · rintro _ ⟨_, ⟨f, hfS, rfl⟩, rfl⟩
    refine ⟨⟨MvPolynomial.X 0 * f.1, by
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul f.2⟩,
      fun p hp ↦ by simp [map_mul, hfS p hp], Subtype.ext ?_⟩
    rw [dropLastHom_apply, map_mul, show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
      dropLast_X_castSucc, mulVar2_apply, dropLastHom_apply]
  · rintro _ ⟨_, ⟨f, hfS, rfl⟩, rfl⟩
    refine ⟨⟨MvPolynomial.X 1 * f.1, by
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul f.2⟩,
      fun p hp ↦ by simp [map_mul, hfS p hp], Subtype.ext ?_⟩
    rw [dropLastHom_apply, map_mul, show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl,
      dropLast_X_castSucc, mulVar2_apply, dropLastHom_apply]

private lemma avoid_two_image {K : Type*} [Field K] [DecidableEq (ℙ K (Fin 3 → K))]
    (M : Matrix (Fin 3) (Fin 3) K) (hM : IsUnit M.det) {S : Finset (ℙ K (Fin 3 → K))}
    (havoid : ∀ p ∈ S, (M⁻¹.mulVec p.rep) 2 ≠ 0) :
    ∀ p' ∈ S.image (Projectivization.map (mulVecEquiv M hM).toLinearMap
      (mulVecEquiv M hM).injective), p'.rep 2 ≠ 0 := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨a, ha0, ha⟩ := projMap_rep_eq_smul (mulVecEquiv M hM) p
  rw [ha, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero ha0 (havoid p hp)

private lemma mulVec_mulVecEquiv {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) (v : Fin n → K) :
    M.mulVec (mulVecEquiv M hM v) = v := by
  change M.mulVec (M⁻¹.mulVec v) = v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

private lemma hilbPt_le_succ_of_infinite {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    hilbPt S r ≤ hilbPt S (r + 1) := by
  classical
  let U : ℙ K (Fin n → K) → Submodule K (Fin n → K) := fun p ↦
    { carrier := { a | ∑ i, a i * p.rep i = 0 }
      add_mem' := fun {a b} ha hb ↦ by
        change ∑ i, (a i + b i) * p.rep i = 0
        simp only [add_mul, Finset.sum_add_distrib]; rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        change ∑ i, (c * a i) * p.rep i = 0
        simp only [mul_assoc, ← Finset.mul_sum]; rw [ha, mul_zero] }
  have hU : ∀ W ∈ S.image U, W ≠ ⊤ := by
    intro W hW htop
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp p.rep_ne_zero
    have hmem : (Pi.single i₀ (1 : K) : Fin n → K) ∈ U p := by rw [htop]; trivial
    have h0 : ∑ i, (Pi.single i₀ (1 : K) : Fin n → K) i * p.rep i = 0 := hmem
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    exact hi₀ h0
  obtain ⟨a, ha⟩ := exists_forall_notMem_of_ne_top (S.image U) hU
  let ℓ : MvPolynomial (Fin n) K := ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  have hℓ_hom : ℓ.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C _ (a i)).mul (MvPolynomial.isHomogeneous_X K i)
  have hℓ_ne : ∀ p ∈ S, MvPolynomial.eval p.rep ℓ ≠ 0 := fun p hp ↦ by
    have hnot : a ∉ U p := ha (U p) (Finset.mem_image_of_mem U hp)
    simpa [ℓ, U] using hnot
  let φ : LinearMap.range (evalPtHom S r) →ₗ[K] LinearMap.range (evalPtHom S (r + 1)) :=
    { toFun := fun y ↦
        ⟨fun p ↦ MvPolynomial.eval p.1.rep ℓ * y.1 p, by
          obtain ⟨f, hf⟩ := y.2
          refine ⟨⟨ℓ * f.1, by rw [Nat.add_comm]; exact hℓ_hom.mul f.2⟩, funext fun p ↦ ?_⟩
          change MvPolynomial.eval p.1.rep (ℓ * f.1) = MvPolynomial.eval p.1.rep ℓ * y.1 p
          rw [map_mul, ← hf]; rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (funext fun _ ↦ by simp; ring) }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext (funext fun p ↦
    mul_left_cancel₀ (hℓ_ne p.1 p.2) (congrFun (congrArg Subtype.val hxy) p))
  rw [hilbPt_eq_finrank_range, hilbPt_eq_finrank_range]
  calc Module.finrank K (LinearMap.range (evalPtHom S r))
      = Module.finrank K (LinearMap.range φ) := (LinearMap.finrank_range_of_inj hφ_inj).symm
    _ ≤ Module.finrank K (LinearMap.range (evalPtHom S (r + 1))) := Submodule.finrank_le _

/-- The Hilbert function `hilbPt S` is non-decreasing. -/
lemma hilbPt_mono {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) : Monotone (hilbPt S) := by
  classical
  refine monotone_nat_of_le_succ fun r ↦ ?_
  let S' := S.image (projBaseChange K (AlgebraicClosure K))
  rw [← hilbPt_image_projBaseChange (L := AlgebraicClosure K) S r,
    ← hilbPt_image_projBaseChange (L := AlgebraicClosure K) S (r + 1)]
  exact hilbPt_le_succ_of_infinite S' r

/-- Telescoping sum of first differences `deltaPt S`:
`∑ j ∈ range (r + 1), deltaPt S j = hilbPt S r`. -/
lemma sum_deltaPt_eq_hilbPt {n : ℕ} {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin n → K))) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), deltaPt S j = hilbPt S r := by
  induction r with
  | zero => simp [deltaPt]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hmono : hilbPt S r ≤ hilbPt S (r + 1) := hilbPt_mono S (Nat.le_succ r)
    simp only [deltaPt]
    omega

private lemma deltaPt_succ_le_of_lt_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    {S : Finset (ℙ K (Fin 3 → K))} {r : ℕ} (hlt : deltaPt S r < r + 1) :
    deltaPt S (r + 1) ≤ deltaPt S r := by
  classical
  obtain ⟨M, hM, havoid, _⟩ :=
    exists_good_coord_three S (F := (1 : MvPolynomial (Fin 3) K)) one_ne_zero
  let e := mulVecEquiv M hM
  let S' := S.image (Projectivization.map e.toLinearMap e.injective)
  have havoid' : ∀ p' ∈ S', p'.rep 2 ≠ 0 := avoid_two_image M hM havoid
  rw [← deltaPt_linearSubst M hM S r] at hlt ⊢
  rw [← deltaPt_linearSubst M hM S (r + 1)]
  change deltaPt S' r < r + 1 at hlt; change deltaPt S' (r + 1) ≤ deltaPt S' r
  have hd_r := deltaPt_eq_sub_finrank_dropLast havoid' r
  have hd_s := deltaPt_eq_sub_finrank_dropLast havoid' (r + 1)
  have hfin2 : Module.Finite K (homSub 2 K (r + 1)) := finite_homSub 2 K (r + 1)
  have _ : Module.Finite K (homSub 2 K r) := finite_homSub 2 K r
  have hle_r : Module.finrank K (ptDropIdeal S' r) ≤ r + 1 :=
    (Submodule.finrank_le _).trans_eq (finrank_homSub_two K r)
  have hne : ptDropIdeal S' r ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot, Nat.sub_zero] at hd_r; omega
  have h1 := finrank_shiftSum_ge hne
  have h2 := Submodule.finrank_mono (shiftSum_ptDropIdeal_le S' r)
  omega

/-- Planar Hilbert-difference descent: if `Δ_S(r) < r + 1`, then `Δ_S(r + 1) ≤ Δ_S(r)`. -/
lemma deltaPt_succ_le_of_lt {K : Type*} [Field K]
    {S : Finset (ℙ K (Fin 3 → K))} {r : ℕ} (hlt : deltaPt S r < r + 1) :
    deltaPt S (r + 1) ≤ deltaPt S r := by
  classical
  let S' := S.image (projBaseChange K (AlgebraicClosure K))
  rw [← deltaPt_image_projBaseChange (L := AlgebraicClosure K) S r] at hlt ⊢
  rw [← deltaPt_image_projBaseChange (L := AlgebraicClosure K) S (r + 1)]
  exact deltaPt_succ_le_of_lt_algClosed (S := S') hlt

/-- Early stabilization for planar point sets: if `Δ_S(r + 1) = 0`, then `h_S(r) = #S`. -/
lemma deltaPt_eq_zero_imp_hilbPt_eq_card {K : Type*} [Field K]
    {S : Finset (ℙ K (Fin 3 → K))} {r : ℕ} (h0 : deltaPt S (r + 1) = 0) :
    hilbPt S r = #S := by
  have hall : ∀ k : ℕ, deltaPt S (r + 1 + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hlt : deltaPt S (r + 1 + k) < r + 1 + k + 1 := by omega
      have hle := deltaPt_succ_le_of_lt hlt
      rw [show r + 1 + (k + 1) = r + 1 + k + 1 by omega]; omega
  have hconst : ∀ k : ℕ, hilbPt S (r + k) = hilbPt S r := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmono : hilbPt S (r + k) ≤ hilbPt S (r + k + 1) := hilbPt_mono S (Nat.le_succ (r + k))
      have hd : hilbPt S (r + k + 1) - hilbPt S (r + k) = 0 := by
        simpa [deltaPt, Nat.add_assoc, Nat.add_comm 1 k] using hall k
      rw [show r + (k + 1) = r + k + 1 by omega]; omega
  have hbig := hilbPt_eq_card_of_ge S (r := r + #S) (by omega)
  rw [hconst #S] at hbig
  exact hbig

private noncomputable def mulHomPoly {n a b c : ℕ} {K : Type*} [Field K]
    {g : MvPolynomial (Fin n) K} (hg : g.IsHomogeneous a) (h : a + b = c) :
    homSub n K b →ₗ[K] homSub n K c where
  toFun q := ⟨g * q.1, h ▸ hg.mul q.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' r _ := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

private lemma deltaPt_le_of_vanishes_hom_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    {S : Finset (ℙ K (Fin 3 → K))} {e : ℕ} {g₀ : MvPolynomial (Fin 3) K}
    (hg0 : g₀ ≠ 0) (hg_hom : g₀.IsHomogeneous e)
    (hS : ∀ p ∈ S, MvPolynomial.eval p.rep g₀ = 0) (r : ℕ) :
    deltaPt S r ≤ e := by
  classical
  obtain ⟨M, hM, havoid, hdrop_ne⟩ := exists_good_coord_three S hg0
  let eqv := mulVecEquiv M hM
  let S' := S.image (Projectivization.map eqv.toLinearMap eqv.injective)
  have havoid' : ∀ p' ∈ S', p'.rep 2 ≠ 0 := avoid_two_image M hM havoid
  rw [← deltaPt_linearSubst M hM S r, deltaPt_eq_sub_finrank_dropLast havoid' r]
  by_cases hre : r < e
  · omega
  · push Not at hre
    have hfin2 : Module.Finite K (homSub 2 K r) := finite_homSub 2 K r
    let g₁ := MvPolynomial.linearSubst M g₀
    have hg₁_hom : g₁.IsHomogeneous e := hg_hom.linearSubst M
    have hg₁_S' : ∀ p' ∈ S', MvPolynomial.eval p'.rep g₁ = 0 := by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨a, _, ha⟩ := projMap_rep_eq_smul eqv p
      have hMe : M.mulVec (eqv p.rep) = p.rep := mulVec_mulVecEquiv M hM p.rep
      rw [ha, hg₁_hom.eval_smul, MvPolynomial.eval_linearSubst, hMe, hS p hp, mul_zero]
    let φ := mulHomPoly (isHomogeneous_dropLast hg₁_hom) (Nat.add_sub_cancel' hre)
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      Subtype.ext (mul_left_cancel₀ hdrop_ne (congrArg Subtype.val hab))
    have hsub : LinearMap.range φ ≤ ptDropIdeal S' r := by
      rintro _ ⟨q, rfl⟩
      have hq_ren : (MvPolynomial.rename Fin.castSucc q.1).IsHomogeneous (r - e) :=
        isHomogeneous_rename_castSucc q.2
      refine ⟨⟨g₁ * MvPolynomial.rename Fin.castSucc q.1, by
          have h := hg₁_hom.mul hq_ren; rwa [Nat.add_sub_cancel' hre] at h⟩,
        fun p' hp' ↦ by simp [map_mul, hg₁_S' p' hp'], Subtype.ext ?_⟩
      rw [dropLastHom_apply, map_mul, dropLast_rename_castSucc]; rfl
    have hge : r - e + 1 ≤ Module.finrank K (ptDropIdeal S' r) := by
      calc r - e + 1 = Module.finrank K (homSub 2 K (r - e)) := (finrank_homSub_two K _).symm
        _ = Module.finrank K (LinearMap.range φ) := (LinearMap.finrank_range_of_inj hφ_inj).symm
        _ ≤ Module.finrank K (ptDropIdeal S' r) := Submodule.finrank_mono hsub
    omega

/-- Hypersurface degree bound: if a nonzero homogeneous polynomial `g₀` of degree `e` vanishes on
`S ⊂ ℙ²(K)`, then `Δ_S(r) ≤ e` for all `r`. -/
lemma deltaPt_le_of_vanishes_hom {K : Type*} [Field K]
    {S : Finset (ℙ K (Fin 3 → K))} {e : ℕ} {g₀ : MvPolynomial (Fin 3) K}
    (hg0 : g₀ ≠ 0) (hg_hom : g₀.IsHomogeneous e)
    (hS : ∀ p ∈ S, MvPolynomial.eval p.rep g₀ = 0) (r : ℕ) :
    deltaPt S r ≤ e := by
  classical
  let L := AlgebraicClosure K
  let S' := S.image (projBaseChange K L)
  let g' := MvPolynomial.map (algebraMap K L) g₀
  have hg'_ne : g' ≠ 0 := fun h ↦
    hg0 ((MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
      (by simpa [g'] using h))
  have hg'_hom : g'.IsHomogeneous e := hg_hom.map (algebraMap K L)
  have hS' : ∀ p' ∈ S', MvPolynomial.eval p'.rep g' = 0 := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨c, _, hc⟩ := projBaseChange_rep_eq_smul K L p
    rw [hc, hg'_hom.eval_smul, eval_map_algebraMap, hS p hp, map_zero, mul_zero]
  rw [← deltaPt_image_projBaseChange (L := L) S r]
  exact deltaPt_le_of_vanishes_hom_algClosed hg'_ne hg'_hom hS' r

private lemma exists_prime_dvd_of_not_isUnit {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a : R} (ha0 : a ≠ 0) (hanu : ¬ IsUnit a) :
    ∃ p, Prime p ∧ p ∣ a := by
  obtain ⟨f, hfp, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha0
  have hf0 : f ≠ 0 := fun h ↦
    hanu (by rw [h, Multiset.prod_zero] at hfa; exact hfa.isUnit_iff.mp isUnit_one)
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hf0
  exact ⟨p, hfp p hp, (Multiset.dvd_prod hp).trans hfa.dvd⟩

private lemma exists_relPrime_pair_in_subspace {K : Type*} [Field K] [Infinite K] {d : ℕ}
    {M : Submodule K (homSub 3 K d)} (hM : M ≠ ⊥)
    (hgcd : ∀ q : MvPolynomial (Fin 3) K, (∀ f ∈ M, q ∣ f.1) → IsUnit q) :
    ∃ P Q : homSub 3 K d, P ∈ M ∧ Q ∈ M ∧ P ≠ 0 ∧ Q ≠ 0 ∧ IsRelPrime P.1 Q.1 := by
  classical
  obtain ⟨P, hPM, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  have hPne : P.1 ≠ 0 := fun h ↦ hP0 (Subtype.ext h)
  by_cases hPu : IsUnit P.1
  · exact ⟨P, P, hPM, hPM, hP0, hP0, fun _ h1 _ ↦ isUnit_of_dvd_unit h1 hPu⟩
  · let F : Finset (MvPolynomial (Fin 3) K) :=
      (UniqueFactorizationMonoid.factors P.1).toFinset
    have hF_irr : ∀ R ∈ F, Irreducible R := fun R hR ↦
      UniqueFactorizationMonoid.irreducible_of_factor R (Multiset.mem_toFinset.mp hR)
    have hF_ne : F.Nonempty := by
      obtain ⟨R, hRp, hRdvd⟩ := exists_prime_dvd_of_not_isUnit hPne hPu
      obtain ⟨R', hR'mem, _⟩ :=
        UniqueFactorizationMonoid.exists_mem_factors_of_dvd hPne hRp.irreducible hRdvd
      exact ⟨R', Multiset.mem_toFinset.mpr hR'mem⟩
    let subR : MvPolynomial (Fin 3) K → Submodule K M := fun R ↦
      { carrier := { q | R ∣ q.1.1 }
        add_mem' := fun ha hb ↦ dvd_add ha hb
        zero_mem' := dvd_zero R
        smul_mem' := fun c _ h ↦ by
          change R ∣ c • _
          rw [Algebra.smul_def]
          exact dvd_mul_of_dvd_right h _ }
    have hsub_ne : ∀ U ∈ F.image subR, U ≠ ⊤ := by
      intro U hU
      obtain ⟨R, hRF, rfl⟩ := Finset.mem_image.mp hU
      intro htop
      have hRu : IsUnit R := hgcd R fun f hfM ↦ by
        have : (⟨f, hfM⟩ : M) ∈ subR R := by rw [htop]; trivial
        exact this
      exact (hF_irr R hRF).not_isUnit hRu
    obtain ⟨Q, hQ⟩ := exists_forall_notMem_of_ne_top (F.image subR) hsub_ne
    have hQ_ndvd : ∀ R ∈ F, ¬ R ∣ Q.1.1 := fun R hRF hdvd ↦
      hQ (subR R) (Finset.mem_image_of_mem _ hRF) hdvd
    have hQ0 : Q.1 ≠ 0 := by
      intro h0
      obtain ⟨R, hRF⟩ := hF_ne
      exact hQ_ndvd R hRF (by rw [h0]; exact dvd_zero R)
    refine ⟨P, Q.1, hPM, Q.2, hP0, hQ0, fun D hDP hDQ ↦ ?_⟩
    by_contra hDnu
    have hD0 : D ≠ 0 := fun h0 ↦ hPne (zero_dvd_iff.mp (h0 ▸ hDP))
    obtain ⟨R₀, hR₀p, hR₀D⟩ := exists_prime_dvd_of_not_isUnit hD0 hDnu
    obtain ⟨R, hRmem, hRass⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hPne hR₀p.irreducible (hR₀D.trans hDP)
    exact hQ_ndvd R (Multiset.mem_toFinset.mpr hRmem)
      (hRass.symm.dvd.trans (hR₀D.trans hDQ))

private lemma exists_nonzero_root_hom_two {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    (hd : 1 ≤ d) {D : MvPolynomial (Fin 2) K} (_hD0 : D ≠ 0) (hDhom : D.IsHomogeneous d) :
    ∃ a : Fin 2 → K, a ≠ 0 ∧ MvPolynomial.eval a D = 0 := by
  classical
  by_cases h10 : MvPolynomial.eval ![1, 0] D = 0
  · exact ⟨![1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), h10⟩
  · let p : Polynomial K := MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial K)] D
    have hcoeff_d : p.coeff d = MvPolynomial.eval ![1, 0] D := by
      have hterm : ∀ s ∈ D.support,
          (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial K)]
            (MvPolynomial.monomial s (D.coeff s))).coeff d =
          MvPolynomial.eval ![1, 0] (MvPolynomial.monomial s (D.coeff s)) := by
        intro s hs
        have hdeg := degree_of_mem_support_hom hDhom hs
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
        rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
          Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
        by_cases hs1 : s 1 = 0
        · have hs0 : s 0 = d := by omega
          simp [hs1, hs0]
        · have hs0 : d ≠ s 0 := by omega
          rw [zero_pow hs1, mul_zero]; simp [hs0]
      simp only [p]
      conv_lhs => rw [D.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      conv_rhs => rw [D.as_sum, map_sum]
      exact Finset.sum_congr rfl fun s hs ↦ by simpa [Polynomial.lcoeff_apply] using hterm s hs
    have hp_deg : p.degree ≠ 0 := fun h0 ↦ h10 (hcoeff_d.symm.trans
      (Polynomial.coeff_eq_zero_of_natDegree_lt
        (by have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega)))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
    refine ⟨![r, 1], fun h0 ↦ one_ne_zero (congrFun h0 1), ?_⟩
    have hev : p.eval r = MvPolynomial.eval ![r, 1] D := by
      simp only [p, aeval_poly_mv]
      have hv : (fun i : Fin 2 ↦ (![Polynomial.X, (1 : Polynomial K)] i).eval r) = ![r, 1] := by
        ext i; fin_cases i <;> simp
      rw [hv]
    exact hev.symm.trans hr

private lemma isRelPrime_dropLast_of_avoid {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    {P Q : MvPolynomial (Fin 3) K} (hPhom : P.IsHomogeneous d) (hQhom : Q.IsHomogeneous d)
    (hrel : IsRelPrime P Q)
    (havoid : ∀ x ∈ P.projectiveZeroSet K ∩ Q.projectiveZeroSet K, x.rep 2 ≠ 0) :
    IsRelPrime (dropLast P) (dropLast Q) := by
  intro D hDP hDQ; by_contra hDnu
  have hnotboth : dropLast P ≠ 0 ∨ dropLast Q ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hXu : IsUnit (MvPolynomial.X (Fin.last 2) : MvPolynomial (Fin 3) K) :=
      hrel ((dropLast_eq_zero_iff_X_dvd P).mp hboth.1) ((dropLast_eq_zero_iff_X_dvd Q).mp hboth.2)
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero_of_field
      (MvPolynomial.X_ne_zero _)).mp hXu
    rw [MvPolynomial.totalDegree_X] at h0; omega
  have hD_prop : D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ 1 ≤ D.totalDegree := by
    have from_one : ∀ {H : MvPolynomial (Fin 2) K}, H ≠ 0 → H.IsHomogeneous d → D ∣ H →
        D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ 1 ≤ D.totalDegree := by
      intro H hH0 hHhom ⟨R, hR⟩
      have hD0 : D ≠ 0 := left_ne_zero_of_mul (hR ▸ hH0)
      have hDhom : D.IsHomogeneous D.totalDegree :=
        (hR ▸ hHhom).of_mul_left (right_ne_zero_of_mul (hR ▸ hH0))
      have hDpos : 1 ≤ D.totalDegree := by
        by_contra h0
        exact hDnu ((MvPolynomial.isUnit_iff_totalDegree_eq_zero_of_field hD0).mpr (by omega))
      exact ⟨hD0, hDhom, hDpos⟩
    rcases hnotboth with hPne | hQne
    · exact from_one hPne (isHomogeneous_dropLast hPhom) hDP
    · exact from_one hQne (isHomogeneous_dropLast hQhom) hDQ
  obtain ⟨a, ha0, haD⟩ := exists_nonzero_root_hom_two hD_prop.2.2 hD_prop.1 hD_prop.2.1
  let v : Fin 3 → K := Fin.snoc (α := fun _ ↦ K) a 0
  have hv0 : v ≠ 0 := fun h ↦ ha0 (funext fun i ↦ by simpa [v] using congrFun h i.castSucc)
  let x : ℙ K (Fin 3 → K) := Projectivization.mk K v hv0
  have hx_zero : ∀ {H : MvPolynomial (Fin 3) K}, H.IsHomogeneous d → D ∣ dropLast H →
      x ∈ H.projectiveZeroSet K := fun {H} hHhom ⟨R, hR⟩ ↦ by
    rw [hHhom.mem_projectiveZeroSet_mk_iff hv0]
    change MvPolynomial.eval v H = 0
    rw [← eval_dropLast, hR, map_mul, haD, zero_mul]
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (Projectivization.mk_rep x)
  have hx2 : x.rep 2 = 0 := by
    have h2 := congrFun hu.symm 2
    rw [Pi.smul_apply, show v 2 = 0 from rfl, smul_zero] at h2; exact h2
  exact havoid x ⟨hx_zero hPhom hDP, hx_zero hQhom hDQ⟩ hx2

private lemma dvd_of_dvd_mul_of_isRelPrime {K : Type*} [Field K] :
    ∀ {G A B C : MvPolynomial (Fin 2) K},
      G ∣ A * B → G ∣ A * C → IsRelPrime B C → G ∣ A := by
  intro G
  induction hdeg : G.totalDegree using Nat.strong_induction_on generalizing G with
  | ind d ih =>
    intro A B C hAB hAC hBC
    by_cases hG0 : G = 0
    · subst hG0
      have h1 : A * B = 0 := zero_dvd_iff.mp hAB
      have h2 : A * C = 0 := zero_dvd_iff.mp hAC
      by_cases hA0 : A = 0
      · rw [hA0]
      · exact absurd (hBC (by rw [(mul_eq_zero.mp h1).resolve_left hA0])
          (by rw [(mul_eq_zero.mp h2).resolve_left hA0])) not_isUnit_zero
    · by_cases hGu : IsUnit G
      · exact hGu.dvd
      · obtain ⟨p, hp, G₁, rfl⟩ := exists_prime_dvd_of_not_isUnit hG0 hGu
        have hpA : p ∣ A := by
          by_contra hnot
          exact hp.not_isUnit (hBC
            ((hp.dvd_or_dvd (dvd_trans (dvd_mul_right p G₁) hAB)).resolve_left hnot)
            ((hp.dvd_or_dvd (dvd_trans (dvd_mul_right p G₁) hAC)).resolve_left hnot))
        obtain ⟨A₁, rfl⟩ := hpA
        have hG₁AB : G₁ ∣ A₁ * B := by
          obtain ⟨q, hq⟩ := hAB
          exact ⟨q, mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩
        have hG₁AC : G₁ ∣ A₁ * C := by
          obtain ⟨q, hq⟩ := hAC
          exact ⟨q, mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩
        have hG₁0 : G₁ ≠ 0 := right_ne_zero_of_mul hG0
        have hp_pos : 1 ≤ p.totalDegree := by
          by_contra h0
          exact hp.not_isUnit
            ((MvPolynomial.isUnit_iff_totalDegree_eq_zero_of_field hp.ne_zero).mpr (by omega))
        have hlt : G₁.totalDegree < d := by
          have hmul := MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero hG₁0; omega
        exact mul_dvd_mul_left p (ih G₁.totalDegree hlt rfl hG₁AB hG₁AC hBC)

private lemma isHomogeneous_of_eq_mul_hom {n d b : ℕ} {K : Type*} [Field K]
    {f g q : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) (hg0 : g ≠ 0)
    (hg : g.IsHomogeneous b) (heq : f = g * q) : q.IsHomogeneous (d - b) := by
  by_cases hq0 : q = 0
  · rw [hq0]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · have hf_ne : f ≠ 0 := by rw [heq]; exact mul_ne_zero hg0 hq0
    have h1 := (heq ▸ hf).of_mul_right hg0
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hg0 hq0
    rw [← heq, hf.totalDegree hf_ne, hg.totalDegree hg0] at hmul
    exact (show q.totalDegree = d - b by omega) ▸ h1

/-- **Davis's Lemma**: if `Δ_S(j) = Δ_S(j + 1) = a` with `1 ≤ a ≤ j`, there exists a nonzero
homogeneous `F ∈ K[X₀, X₁, X₂]` of degree `a` such that the points of `S` on `V(F)`
account for at least `dim W_j - dim W_{j - a}` points. -/
lemma davis_common_factor {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {S : Finset (ℙ K (Fin 3 → K))} {j a : ℕ} (ha : 1 ≤ a) (haj : a ≤ j)
    (hdj : deltaPt S j = a) (hdj1 : deltaPt S (j + 1) = a) :
    ∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous a ∧
      Module.finrank K (homSub 3 K j) - Module.finrank K (homSub 3 K (j - a)) ≤
        #(S.filter fun p ↦ MvPolynomial.eval p.rep F = 0) := by
  classical
  have hIS_ne : ptIdeal S j ≠ ⊥ := by
    obtain ⟨M₀, hM₀, hav₀, _⟩ :=
      exists_good_coord_three S (F := (1 : MvPolynomial (Fin 3) K)) one_ne_zero
    let e₀ := mulVecEquiv M₀ hM₀
    let S₀ := S.image (Projectivization.map e₀.toLinearMap e₀.injective)
    have hav₀' : ∀ p' ∈ S₀, p'.rep 2 ≠ 0 := avoid_two_image M₀ hM₀ hav₀
    have hd₀ : deltaPt S₀ j = a := (deltaPt_linearSubst M₀ hM₀ S j).trans hdj
    rw [deltaPt_eq_sub_finrank_dropLast hav₀' j] at hd₀
    have hdrop_pos : 1 ≤ Module.finrank K (ptDropIdeal S₀ j) := by omega
    have hI₀_ne : ptIdeal S₀ j ≠ ⊥ := fun hbot ↦ by
      have : ptDropIdeal S₀ j = ⊥ := by simp [ptDropIdeal, hbot]
      rw [this, finrank_bot] at hdrop_pos; omega
    intro hbot
    have hfin_j : Module.Finite K (homSub 3 K j) := finite_homSub 3 K j
    have hh0 : hilbPt S₀ j = hilbPt S j := hilbPt_linearSubst M₀ hM₀ S j
    have hI₀_pos : 0 < Module.finrank K (ptIdeal S₀ j) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr (by
        obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀_ne
        exact ⟨⟨f, hf⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩)
    have hle : Module.finrank K (ptIdeal S₀ j) ≤ Module.finrank K (homSub 3 K j) :=
      Submodule.finrank_le _
    rw [hilbPt, hilbPt, hbot, finrank_bot, Nat.sub_zero] at hh0; omega
  let P_pred : ℕ → Prop := fun b ↦
    ∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous b ∧ ∀ f ∈ ptIdeal S j, F ∣ f.1
  have hP0 : P_pred 0 := ⟨1, one_ne_zero, MvPolynomial.isHomogeneous_one _ _, fun _ _ ↦ one_dvd _⟩
  have hP_le : ∀ b, P_pred b → b ≤ j := by
    rintro b ⟨F, hF0, hFhom, hFdvd⟩
    obtain ⟨f, hfS, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIS_ne
    obtain ⟨q, hq⟩ := hFdvd f hfS
    have hf_ne : f.1 ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf_ne)
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hF0 hq_ne
    rw [← hq, f.2.totalDegree hf_ne, hFhom.totalDegree hF0] at hmul; omega
  let b := Nat.findGreatest P_pred j
  have hPb : P_pred b := Nat.findGreatest_spec (Nat.zero_le j) hP0
  have hbj : b ≤ j := hP_le b hPb
  obtain ⟨F, hF0, hFhom, hFdvd⟩ := hPb
  let mulF := mulHomPoly hFhom (Nat.add_sub_cancel' hbj)
  let M_sub : Submodule K (homSub 3 K (j - b)) := (ptIdeal S j).comap mulF
  have hM_map : M_sub.map mulF = ptIdeal S j := by
    apply le_antisymm (Submodule.map_comap_le _ _)
    intro f hfS; obtain ⟨q, hq⟩ := hFdvd f hfS
    have hq_hom : q.IsHomogeneous (j - b) := isHomogeneous_of_eq_mul_hom f.2 hF0 hFhom hq
    refine ⟨⟨q, hq_hom⟩, ?_, Subtype.ext hq.symm⟩
    change mulF ⟨q, hq_hom⟩ ∈ ptIdeal S j
    have : mulF ⟨q, hq_hom⟩ = f := Subtype.ext hq.symm; rwa [this]
  have hM_ne : M_sub ≠ ⊥ := fun h0 ↦ by
    rw [h0, Submodule.map_bot] at hM_map; exact hIS_ne hM_map.symm
  have hM_gcd : ∀ r : MvPolynomial (Fin 3) K, (∀ q ∈ M_sub, r ∣ q.1) → IsUnit r := by
    intro r hr; by_contra hnu
    obtain ⟨q₀, hq₀M, hq₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
    have hq₀_ne : q₀.1 ≠ 0 := fun h ↦ hq₀0 (Subtype.ext h)
    obtain ⟨s, hs⟩ := hr q₀ hq₀M
    have hr_ne : r ≠ 0 := left_ne_zero_of_mul (hs ▸ hq₀_ne)
    have hr_hom : r.IsHomogeneous r.totalDegree :=
      (hs ▸ q₀.2).of_mul_left (right_ne_zero_of_mul (hs ▸ hq₀_ne))
    have hr_pos : 1 ≤ r.totalDegree := by
      by_contra h0
      exact hnu ((MvPolynomial.isUnit_iff_totalDegree_eq_zero_of_field hr_ne).mpr (by omega))
    have hFr_P : P_pred (b + r.totalDegree) := by
      refine ⟨F * r, mul_ne_zero hF0 hr_ne, hFhom.mul hr_hom, fun f hfS ↦ ?_⟩
      rw [← hM_map] at hfS; obtain ⟨q, hqM, rfl⟩ := hfS
      exact mul_dvd_mul_left F (hr q hqM)
    have hle := Nat.le_findGreatest (hP_le _ hFr_P) hFr_P; omega
  obtain ⟨P, Q, hPM, hQM, _, _, hPQ_rel⟩ := exists_relPrime_pair_in_subspace hM_ne hM_gcd
  have hB_fin : (P.1.projectiveZeroSet K ∩ Q.1.projectiveZeroSet K).Finite :=
    P.2.finite_inter_projectiveZeroSet K Q.2 hPQ_rel
  obtain ⟨N, hN, havoid_all, hdropF'⟩ := exists_good_coord_three (S ∪ hB_fin.toFinset) hF0
  let eqv := mulVecEquiv N hN
  let S' := S.image (Projectivization.map eqv.toLinearMap eqv.injective)
  let F' := MvPolynomial.linearSubst N F
  let P' := MvPolynomial.linearSubst N P.1
  let Q' := MvPolynomial.linearSubst N Q.1
  have hF'_hom : F'.IsHomogeneous b := hFhom.linearSubst N
  have hF'_ne : F' ≠ 0 := fun h0 ↦ by
    dsimp only [F'] at h0; rw [h0, map_zero] at hdropF'; exact hdropF' rfl
  have hP'_hom : P'.IsHomogeneous (j - b) := P.2.linearSubst N
  have hQ'_hom : Q'.IsHomogeneous (j - b) := Q.2.linearSubst N
  have hinv_subst : ∀ f : MvPolynomial (Fin 3) K,
      MvPolynomial.linearSubst N⁻¹ (MvPolynomial.linearSubst N f) = f := fun f ↦ by
    rw [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv N hN,
      MvPolynomial.linearSubst_one]; rfl
  have hfwd_subst : ∀ f : MvPolynomial (Fin 3) K,
      MvPolynomial.linearSubst N (MvPolynomial.linearSubst N⁻¹ f) = f := fun f ↦ by
    rw [← MvPolynomial.linearSubst_mul_apply, Matrix.nonsing_inv_mul N hN,
      MvPolynomial.linearSubst_one]; rfl
  have hPQ'_rel : IsRelPrime P' Q' := by
    intro D hDP hDQ
    have pull : ∀ {H : MvPolynomial (Fin 3) K}, D ∣ MvPolynomial.linearSubst N H →
        MvPolynomial.linearSubst N⁻¹ D ∣ H := fun ⟨r, hr⟩ ↦ ⟨MvPolynomial.linearSubst N⁻¹ r, by
      have := congrArg (MvPolynomial.linearSubst N⁻¹) hr
      simpa [hinv_subst, map_mul] using this⟩
    simpa [hfwd_subst] using
      (hPQ_rel (pull hDP) (pull hDQ)).map (MvPolynomial.linearSubst N).toRingHom
  have havoid_S' : ∀ p' ∈ S', p'.rep 2 ≠ 0 :=
    avoid_two_image N hN fun p hp ↦ havoid_all p (Finset.mem_union_left _ hp)
  have havoid_PQ' : ∀ x ∈ P'.projectiveZeroSet K ∩ Q'.projectiveZeroSet K, x.rep 2 ≠ 0 := by
    intro x ⟨hxP, hxQ⟩
    let y := Projectivization.map eqv.symm.toLinearMap eqv.symm.injective x
    obtain ⟨c, _, hc⟩ := projMap_rep_eq_smul eqv.symm x
    have hy_eq : eqv.symm x.rep = N.mulVec x.rep := rfl
    have lift_mem : ∀ {H : MvPolynomial (Fin 3) K} (hH : H.IsHomogeneous (j - b)),
        x ∈ (MvPolynomial.linearSubst N H).projectiveZeroSet K → y ∈ H.projectiveZeroSet K := by
      intro H hH hxH
      rw [hH.mem_projectiveZeroSet_iff_aeval_rep]; change MvPolynomial.eval y.rep H = 0
      have hx0 : MvPolynomial.eval x.rep (MvPolynomial.linearSubst N H) = 0 :=
        ((hH.linearSubst N).mem_projectiveZeroSet_iff_aeval_rep x).mp hxH
      rw [hc, hH.eval_smul, hy_eq, ← MvPolynomial.eval_linearSubst, hx0, mul_zero]
    have hy2 := havoid_all y (Finset.mem_union_right _
      (hB_fin.mem_toFinset.mpr ⟨lift_mem P.2 hxP, lift_mem Q.2 hxQ⟩))
    have hxy : N⁻¹.mulVec y.rep = c • x.rep := by
      rw [hc, Matrix.mulVec_smul, hy_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN,
        Matrix.one_mulVec]
    rw [hxy, Pi.smul_apply, smul_eq_mul] at hy2; exact right_ne_zero_of_mul hy2
  have hrel_drop : IsRelPrime (dropLast P') (dropLast Q') :=
    isRelPrime_dropLast_of_avoid hP'_hom hQ'_hom hPQ'_rel havoid_PQ'
  have hF'_dvd_j : ∀ f ∈ ptIdeal S' j, F' ∣ f.1 := by
    intro f hfS'
    have hf_orig : (⟨MvPolynomial.linearSubst N⁻¹ f.1,
        f.2.linearSubst N⁻¹⟩ : homSub 3 K j) ∈ ptIdeal S j := fun p hp ↦ by
      obtain ⟨c, hc0, hc⟩ := projMap_rep_eq_smul eqv p
      have h0 := hfS' _ (Finset.mem_image_of_mem _ hp)
      rw [hc, f.2.eval_smul] at h0
      have h1 : MvPolynomial.eval (N⁻¹.mulVec p.rep) f.1 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hc0)
      simpa [MvPolynomial.eval_linearSubst] using h1
    obtain ⟨q, hq⟩ := hFdvd _ hf_orig
    refine ⟨MvPolynomial.linearSubst N q, ?_⟩
    have := congrArg (MvPolynomial.linearSubst N) hq
    simpa [F', hfwd_subst, map_mul] using this
  have hsubst_mem : ∀ f ∈ ptIdeal S j,
      (⟨MvPolynomial.linearSubst N f.1,
        f.2.linearSubst N⟩ : homSub 3 K j) ∈ ptIdeal S' j := by
    intro f hfS p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨c, _, hc⟩ := projMap_rep_eq_smul eqv p
    have hNe : N.mulVec (eqv p.rep) = p.rep := mulVec_mulVecEquiv N hN p.rep
    rw [hc, (f.2.linearSubst N).eval_smul, MvPolynomial.eval_linearSubst, hNe, hfS p hp, mul_zero]
  have hd'_j : deltaPt S' j = a := (deltaPt_linearSubst N hN S j).trans hdj
  have hd'_j1 : deltaPt S' (j + 1) = a := (deltaPt_linearSubst N hN S (j + 1)).trans hdj1
  have hJ_dim : Module.finrank K (ptDropIdeal S' j) = j + 1 - a := by
    have h := deltaPt_eq_sub_finrank_dropLast havoid_S' j
    have _ := finite_homSub 2 K j
    have hle : Module.finrank K (ptDropIdeal S' j) ≤ j + 1 :=
      (finrank_homSub_two K j) ▸ Submodule.finrank_le _
    omega
  have hJ1_dim : Module.finrank K (ptDropIdeal S' (j + 1)) = j + 2 - a := by
    have h := deltaPt_eq_sub_finrank_dropLast havoid_S' (j + 1)
    have _ := finite_homSub 2 K (j + 1)
    have hle : Module.finrank K (ptDropIdeal S' (j + 1)) ≤ j + 2 :=
      (finrank_homSub_two K (j + 1)) ▸ Submodule.finrank_le _
    omega
  have hJ_ne : ptDropIdeal S' j ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hJ_dim; omega
  have _ := finite_homSub 2 K (j + 1)
  have hshift_sub : shiftSum (ptDropIdeal S' j) ≤ ptDropIdeal S' (j + 1) :=
    shiftSum_ptDropIdeal_le S' j
  have hshift_ge := finrank_shiftSum_ge hJ_ne
  have hshift_le := Submodule.finrank_mono hshift_sub
  have hshift_dim : Module.finrank K (shiftSum (ptDropIdeal S' j)) =
      Module.finrank K (ptDropIdeal S' j) + 1 := by omega
  have hshift_eq : shiftSum (ptDropIdeal S' j) = ptDropIdeal S' (j + 1) :=
    Submodule.eq_of_le_of_finrank_eq hshift_sub (by omega)
  obtain ⟨G, hG0, hGhom, hGdvd⟩ := exists_common_divisor_bivariate hJ_ne hshift_dim
  have hGdeg : (j + 1) - Module.finrank K (ptDropIdeal S' j) = a := by omega
  rw [hGdeg] at hGhom
  have hG_prod : ∀ {R : homSub 3 K (j - b)}, R ∈ M_sub →
      G ∣ dropLast F' * dropLast (MvPolynomial.linearSubst N R.1) := by
    intro R hRM
    have hmem : (⟨F' * MvPolynomial.linearSubst N R.1, by
        have h := hF'_hom.mul (R.2.linearSubst N); rwa [Nat.add_sub_cancel' hbj] at h⟩ :
        homSub 3 K j) ∈ ptIdeal S' j := by
      simpa [F', mulF, mulHomPoly, map_mul] using hsubst_mem (mulF R) hRM
    simpa [dropLastHom_apply, map_mul] using hGdvd _ (Submodule.mem_map_of_mem hmem)
  have hG_F' : G ∣ dropLast F' :=
    dvd_of_dvd_mul_of_isRelPrime (hG_prod hPM) (hG_prod hQM) hrel_drop
  have hab : a ≤ b := by
    obtain ⟨r, hr⟩ := hG_F'
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hdropF')
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hG0 hr0
    rw [← hr, (isHomogeneous_dropLast hF'_hom).totalDegree hdropF', hGhom.totalDegree hG0] at hmul
    omega
  have hba : b ≤ a := by
    have _ := finite_homSub 2 K j
    let mulDF := mulHomPoly (isHomogeneous_dropLast hF'_hom) (Nat.add_sub_cancel' hbj)
    have hsub : ptDropIdeal S' j ≤ LinearMap.range mulDF := by
      rintro _ ⟨f, hfS', rfl⟩; obtain ⟨q, hq⟩ := hF'_dvd_j f hfS'
      have hq_hom : q.IsHomogeneous (j - b) := isHomogeneous_of_eq_mul_hom f.2 hF'_ne hF'_hom hq
      refine ⟨⟨dropLast q, isHomogeneous_dropLast hq_hom⟩, Subtype.ext ?_⟩
      rw [dropLastHom_apply, hq, map_mul]; rfl
    have hle := Submodule.finrank_mono hsub
    have hrg : Module.finrank K (LinearMap.range mulDF) ≤ j - b + 1 := by
      have _ := finite_homSub 2 K (j - b)
      exact (LinearMap.finrank_range_le mulDF).trans_eq (finrank_homSub_two K (j - b))
    omega
  have hba_eq : b = a := le_antisymm hba hab
  have hF'_hom_a : F'.IsHomogeneous a := hba_eq ▸ hF'_hom
  have hF'_dvd_j1 : ∀ f ∈ ptIdeal S' (j + 1), F' ∣ f.1 := by
    intro f hfS'
    have hmem_drop : dropLastHom 2 K (j + 1) f ∈ shiftSum (ptDropIdeal S' j) := by
      rw [hshift_eq]; exact Submodule.mem_map_of_mem hfS'
    rw [shiftSum_eq] at hmem_drop
    obtain ⟨_, ⟨_, ⟨f₀, hf₀, rfl⟩, rfl⟩, _, ⟨_, ⟨f₁, hf₁, rfl⟩, rfl⟩, huv⟩ :=
      Submodule.mem_sup.mp hmem_drop
    have hw_hom :
        (f.1 - (MvPolynomial.X 0 * f₀.1 + MvPolynomial.X 1 * f₁.1)).IsHomogeneous (j + 1) := by
      have mulX : ∀ (i : Fin 3) (g : homSub 3 K j),
          (MvPolynomial.X i * g.1).IsHomogeneous (j + 1) := fun i g ↦ by
        simpa [add_comm] using (MvPolynomial.isHomogeneous_X K i).mul g.2
      exact f.2.sub ((mulX 0 f₀).add (mulX 1 f₁))
    let w : homSub 3 K (j + 1) := ⟨_, hw_hom⟩
    have hw_ker : w ∈ LinearMap.ker (dropLastHom 2 K (j + 1)) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext; rw [dropLastHom_apply]
      have huv1 : MvPolynomial.X 0 * dropLast f₀.1 + MvPolynomial.X 1 * dropLast f₁.1 =
          dropLast f.1 := by
        simpa [mulVar2_apply, dropLastHom_apply] using congrArg Subtype.val huv
      simp only [w, map_sub, map_add, map_mul]
      rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
        show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl,
        dropLast_X_castSucc, dropLast_X_castSucc, huv1, sub_self]; rfl
    rw [← range_mulLastHom_eq_ker_dropLastHom] at hw_ker
    obtain ⟨f₂, hf₂⟩ := hw_ker
    have hf₂_S' : f₂ ∈ ptIdeal S' j := fun p hp ↦ by
      have hw0 : MvPolynomial.eval p.rep w.1 = 0 := by simp [w, hfS' p hp, hf₀ p hp, hf₁ p hp]
      rw [← congrArg Subtype.val hf₂, mulLastHom_apply, map_mul, MvPolynomial.eval_X] at hw0
      exact (mul_eq_zero.mp hw0).resolve_left (havoid_S' p hp)
    have hf_eq : f.1 = MvPolynomial.X 0 * f₀.1 + MvPolynomial.X 1 * f₁.1 +
        MvPolynomial.X (Fin.last 2) * f₂.1 := by
      have h1 := congrArg Subtype.val hf₂; rw [mulLastHom_apply] at h1
      change MvPolynomial.X (Fin.last 2) * f₂.1 =
        f.1 - (MvPolynomial.X 0 * f₀.1 + MvPolynomial.X 1 * f₁.1) at h1
      linear_combination -h1
    rw [hf_eq]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hF'_dvd_j f₀ hf₀) _)
      (dvd_mul_of_dvd_right (hF'_dvd_j f₁ hf₁) _))
      (dvd_mul_of_dvd_right (hF'_dvd_j f₂ hf₂_S') _)
  let S₁' := S'.filter fun p ↦ MvPolynomial.eval p.rep F' = 0
  let S₂' := S'.filter fun p ↦ MvPolynomial.eval p.rep F' ≠ 0
  have hS'_card : #S' = #S₁' + #S₂' :=
    (Finset.card_filter_add_card_filter_not (s := S')
      fun p ↦ MvPolynomial.eval p.rep F' = 0).symm
  have hI_eq : ∀ r : ℕ, a ≤ r → (∀ f ∈ ptIdeal S' r, F' ∣ f.1) →
      Module.finrank K (ptIdeal S' r) = Module.finrank K (ptIdeal S₂' (r - a)) := by
    intro r har hdvd
    let mulF'r := mulHomPoly hF'_hom_a (Nat.add_sub_cancel' har)
    have hinj : Function.Injective mulF'r := fun x y hxy ↦
      Subtype.ext (mul_left_cancel₀ hF'_ne (congrArg Subtype.val hxy))
    have hmap : (ptIdeal S₂' (r - a)).map mulF'r = ptIdeal S' r := by
      ext f; simp only [Submodule.mem_map, mem_ptIdeal_iff]; constructor
      · rintro ⟨q, hq, rfl⟩ p hp
        change MvPolynomial.eval p.rep (F' * q.1) = 0; rw [map_mul]
        by_cases hFp : MvPolynomial.eval p.rep F' = 0
        · rw [hFp, zero_mul]
        · rw [hq p (Finset.mem_filter.mpr ⟨hp, hFp⟩), mul_zero]
      · intro hfS'; obtain ⟨q, hq⟩ := hdvd f hfS'
        refine ⟨⟨q, isHomogeneous_of_eq_mul_hom f.2 hF'_ne hF'_hom_a hq⟩, fun p hp ↦ ?_,
          Subtype.ext hq.symm⟩
        have hp' := Finset.mem_filter.mp hp
        have h0 := hfS' p hp'.1; rw [hq, map_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hp'.2
    rw [← hmap, finrank_map_of_inj hinj]
  have hI_j := hI_eq j haj hF'_dvd_j
  have hI_j1 := hI_eq (j + 1) (by omega) hF'_dvd_j1
  rw [show j + 1 - a = j - a + 1 by omega] at hI_j1
  have hd₂_zero : deltaPt S₂' (j - a + 1) = 0 := by
    have _ := finite_homSub 3 K j; have _ := finite_homSub 3 K (j + 1)
    have _ := finite_homSub 3 K (j - a); have _ := finite_homSub 3 K (j - a + 1)
    have hw : ∀ m : ℕ, Module.finrank K (homSub 3 K (m + 1)) =
        Module.finrank K (homSub 3 K m) + (m + 2) := fun m ↦ by
      have h := finrank_homSub_succ 2 K m
      rwa [show (2 + 1 : ℕ) = 3 from rfl, finrank_homSub_two] at h
    have hw_j := hw j; have hw_ja := hw (j - a)
    have := Submodule.finrank_le (ptIdeal S' j); have := Submodule.finrank_le (ptIdeal S' (j + 1))
    have := Submodule.finrank_le (ptIdeal S₂' (j - a))
    have := Submodule.finrank_le (ptIdeal S₂' (j - a + 1))
    have hstep' : hilbPt S' (j + 1) - hilbPt S' j = a := hd'_j1
    have hmono' : hilbPt S' j ≤ hilbPt S' (j + 1) := hilbPt_mono S' (Nat.le_succ j)
    simp only [deltaPt, hilbPt] at hstep' hmono' ⊢; omega
  have hh₂ : hilbPt S₂' (j - a) = #S₂' := deltaPt_eq_zero_imp_hilbPt_eq_card hd₂_zero
  have hh'_le : hilbPt S' j ≤ #S' := hilbPt_le_card S' j
  have hbound' : Module.finrank K (homSub 3 K j) -
      Module.finrank K (homSub 3 K (j - a)) ≤ #S₁' := by
    have _ := finite_homSub 3 K j; have _ := finite_homSub 3 K (j - a)
    have := Submodule.finrank_le (ptIdeal S' j); have := Submodule.finrank_le (ptIdeal S₂' (j - a))
    simp only [hilbPt] at hh₂ hh'_le; omega
  have hS₁_eq : #S₁' = #(S.filter fun p ↦ MvPolynomial.eval p.rep F = 0) := by
    have hback : ∀ p : ℙ K (Fin 3 → K),
        Projectivization.map eqv.symm.toLinearMap eqv.symm.injective
          (Projectivization.map eqv.toLinearMap eqv.injective p) = p := fun p ↦ by
      induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
    refine Finset.card_bij (fun p _ ↦ Projectivization.map eqv.symm.toLinearMap
        eqv.symm.injective p) ?_
      (fun _ _ _ _ h ↦ Projectivization.map_injective eqv.symm.toLinearMap eqv.symm.injective h)
      fun p hp ↦ ?_
    · intro p' hp'
      have h1 := Finset.mem_filter.mp hp'; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp h1.1
      rw [hback p, Finset.mem_filter]; refine ⟨hpS, ?_⟩
      obtain ⟨c, hc0, hc⟩ := projMap_rep_eq_smul eqv p
      have h0 := h1.2
      rw [hc, hF'_hom_a.eval_smul, MvPolynomial.eval_linearSubst, mulVec_mulVecEquiv N hN] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hc0)
    · have h1 := Finset.mem_filter.mp hp
      refine ⟨Projectivization.map eqv.toLinearMap eqv.injective p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1.1, ?_⟩, hback p⟩
      obtain ⟨c, _, hc⟩ := projMap_rep_eq_smul eqv p
      rw [hc, hF'_hom_a.eval_smul, MvPolynomial.eval_linearSubst, mulVec_mulVecEquiv N hN,
        h1.2, mul_zero]
  exact ⟨F, hF0, hba_eq ▸ hFhom, hS₁_eq ▸ hbound'⟩

end PointHilbert

end PaperLib.Projectivization
