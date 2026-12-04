/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronTranslate
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveBlowupChart
import Mathlib.Data.Nat.Choose.Sum

/-!
# Local Hypersurface Blowup Chains, `τ = 2` Curve Drop, and Well-Founded Termination

This module unifies Hironaka's polyhedron game (Rows 1–5, all characteristics and arbitrary
residue-field extensions), `τ`-monotonicity, and the Ridge theorem into the local hypersurface
termination engine for 3-dimensional regular local rings:

1. **Directrix Dimension Trichotomy** (`tau_initialForm_bounds`,
   `exists_linForm_pow_of_tau_initialForm_eq_one`): for any `f ∈ 𝔪^m \ 𝔪^{m+1}` (`m ≥ 1`),
   `1 ≤ tau (initialForm f) ≤ 3`; when `tau = 1`, `initialForm f = C c * L^m`.
2. **`τ = 2` Permissible Curve Multiplicity Drop**
   (`notMem_pow_curveBlowup_of_finrank_directrix_eq_two`): in any characteristic and over any
   monic irreducible residue extension `q` of degree `d ≥ 1`, blowing up a permissible curve
   `⟨u, z⟩` at a `dim Dir = 2` point STRICTLY drops the multiplicity (`f' ∉ (𝔪')^m`) in one step.
3. **Full Rows 1–5 Polyhedron Step and Lexicographic Termination**
   (`PreparedPolyhedronState`, `FullPolyhedronStep`, `fullPolyhedronStep_leftmostBNat_le`,
   `fullPolyhedronStep_lex_lt_of_non_stalling`, `no_infinite_non_stalling_polyhedron_chain`,
   `fullPolyhedronChain_eventually_stalling_deg_one`):
   - Every Row 1–5 step (all `d ≥ 1`, arbitrary re-preparation) satisfies
     `leftmostBNat' ≤ leftmostBNat`.
   - Every Row 1–4 step, every Row 5 step with residue degree `d ≥ 2`, and every Row 5 step
     dropping `leftmostBNat` strictly decreases `(leftmostBNat, bottomANat)` in the well-founded
     lexicographic order on `ℕ × ℕ`, ruling out any infinite chain.
   - In any unrestricted infinite Row 1–5 chain, `leftmostBNat` stabilizes and rational `d = 1`
     translations must occur infinitely often past the stabilization index.
4. **Unified Multi-Multiplicity Local Hypersurface Chain Termination**
   (`HighTauState`, `LocalHypersurfaceState`, `LocalHypersurfaceStep`,
   `no_infinite_local_hypersurface_chain`): combines multiplicity drops (including `dim Dir = 3`
   point blowups and `dim Dir = 2` curve blowups) with the `dim Dir = 1` polyhedron measure into a
   single well-founded termination theorem on `(m, leftmostBNat, bottomANat)`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

section DirectrixAndCurveDrop

variable {S S' : Type u} [CommRing S] [CommRing S']

private lemma linForm_eq {R : Type*} [CommSemiring R] (L : Fin 3 → R) :
    lipLinF L = ∑ i : Fin 3, C (L i) * X i := rfl

/-- For any `f ∈ 𝔪^m \ 𝔪^{m+1}` (`m ≥ 1`) in a 3D regular local ring, the `τ`-invariant
`tau (initialForm f)` lies in `{1, 2, 3}`. -/
theorem tau_initialForm_bounds [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} (hm : 1 ≤ m)
    {f : S} (hf : f ∈ maximalIdeal S ^ m) (hf_not : f ∉ maximalIdeal S ^ (m + 1)) :
    1 ≤ tau (initialForm hdim hspan m hf) ∧ tau (initialForm hdim hspan m hf) ≤ 3 := by
  have hF0 : initialForm hdim hspan m hf ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact hf_not
  have hF_hom : (initialForm hdim hspan m hf).IsHomogeneous m :=
    initialForm_isHomogeneous hdim hspan m hf
  exact ⟨tau_pos_of_isHomogeneous_pos hF_hom hF0 hm, tau_le_three _⟩

/-- When `tau (initialForm f) = 1` for `f ∈ 𝔪^m \ 𝔪^{m+1}`, the initial form is a nonzero scalar
multiple of an `m`-th power of a nonzero linear form. -/
theorem exists_linForm_pow_of_tau_initialForm_eq_one [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m) (hf_not : f ∉ maximalIdeal S ^ (m + 1))
    (htau1 : tau (initialForm hdim hspan m hf) = 1) :
    ∃ (L : Fin 3 → ResidueField S) (c : ResidueField S), L ≠ 0 ∧ c ≠ 0 ∧
      initialForm hdim hspan m hf = C c * (lipLinF L) ^ m := by
  have hF0 : initialForm hdim hspan m hf ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact hf_not
  have hF_hom : (initialForm hdim hspan m hf).IsHomogeneous m :=
    initialForm_isHomogeneous hdim hspan m hf
  obtain ⟨L, c, hL0, hc0, _, hFeq⟩ := exists_pow_of_tau_eq_one hF_hom hF0 htau1
  exact ⟨L, c, hL0, hc0, hFeq⟩

/-- **Characteristic-Free `τ = 2` Permissible Curve Multiplicity Drop**:
if `f ∈ 𝔪^m` (`m ≥ 1`) has `dim Dir(in_m(f)) = 2` and lies in `Ideal.span {u, z} ^ m`, then under
ANY `u`-chart blowup of the curve `⟨u, z⟩` (`φ u = u'`, `φ v = v'`, `φ z = u' * w'`,
`z' = Q(w')` with `q = Q mod 𝔪` monic irreducible of arbitrary degree `d ≥ 1`), the strict
transform `f'` (`φ f = u_f * u'^m * f'`) strictly drops multiplicity: `f' ∉ maximalIdeal S' ^ m`.
-/
theorem notMem_pow_curveBlowup_of_finrank_directrix_eq_two
    [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' w' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') {m : ℕ} (hm : 1 ≤ m)
    {Q : Polynomial S} (hQ_monic : Q.Monic) (hq_irr : Irreducible (Q.map (residue S)))
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * w')
    (hz'_eq : z' = (Q.map φ).eval w')
    {f : S} {f' : S'} {u_f : S'ˣ}
    (hf : f ∈ maximalIdeal S ^ m) (hperm : f ∈ Ideal.span ({u, z} : Set S) ^ m)
    (hf_eq : φ f = (u_f : S') * u' ^ m * f')
    (hdir2 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) = 2) :
    f' ∉ maximalIdeal S' ^ m := by
  classical
  intro hf'
  set q : Polynomial (ResidueField S) := Q.map (residue S)
  have hq_monic : q.Monic := hQ_monic.map (residue S)
  have hq_deg_pos : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    hq_irr.not_isUnit ((Polynomial.eq_one_of_monic_natDegree_zero hq_monic h0) ▸ isUnit_one)
  obtain ⟨a, ha_eq⟩ := exists_homog_expansion_pair m hperm
  let P_S : MvPolynomial (Fin 3) S :=
    ∑ k : Fin (m + 1), C (a k) * X (0 : Fin 3) ^ (m - k.1) * X (2 : Fin 3) ^ k.1
  have hPS_hom : P_S.IsHomogeneous m := by
    dsimp only [P_S]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
    have h1 : (C (a k) * (X (0 : Fin 3) : MvPolynomial (Fin 3) S) ^ (m - k.1)).IsHomogeneous
        (m - k.1) := by
      simpa using (isHomogeneous_C (Fin 3) (a k)).mul
        ((isHomogeneous_X S (0 : Fin 3)).pow (m - k.1))
    have h2 := h1.mul ((isHomogeneous_X S (2 : Fin 3)).pow k.1)
    rwa [one_mul, Nat.sub_add_cancel hk_le] at h2
  have hPS_eval : eval (paramTuple u v z) P_S = f := by
    rw [ha_eq]; dsimp only [P_S]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [paramTuple_zero, paramTuple_two]
  have hinit_eq : initialForm hdim hspan m hf = MvPolynomial.map (residue S) P_S :=
    initialForm_eq_of_sub_eval_mem hdim hspan hf hPS_hom
      (by rw [hPS_eval, sub_self]; exact zero_mem _)
  have hu'_ne : u' ≠ 0 := by
    have hsp : Ideal.span ({v', z', u'} : Set S') = maximalIdeal S' := by
      have hs : ({v', z', u'} : Set S') = {u', v', z'} := by ext x; simp; tauto
      rw [hs, hspan']
    exact (quotient_pair_regular_dvr hdim' hsp).2.1 ∘ fun h0 ↦ by simp [h0]
  have huf'_eq : (u_f : S') * f' = ∑ k : Fin (m + 1), φ (a k) * w' ^ k.1 := by
    apply mul_left_cancel₀ (pow_ne_zero m hu'_ne)
    have h1 : u' ^ m * ((u_f : S') * f') = φ f := by rw [hf_eq]; ring
    rw [h1, ha_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
    rw [map_mul, map_mul, map_pow, map_pow, hφu, hφz, mul_pow]
    have hpow : u' ^ (m - k.1) * u' ^ k.1 = u' ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    linear_combination φ (a k) * w' ^ k.1 * hpow
  -- Pass to the DVR `D = S' ⧸ Ideal.span {u', v'}` with uniformizer `π z' = q(π w')`.
  obtain ⟨hregD, hz_bar_ne, hz_bar_span⟩ := quotient_pair_regular_dvr hdim' hspan'
  let D := S' ⧸ Ideal.span ({u', v'} : Set S')
  let π : S' →+* D := Ideal.Quotient.mk (Ideal.span ({u', v'} : Set S'))
  have hker_φ : maximalIdeal S ≤ RingHom.ker (π.comp φ) := by
    rw [← hspan, Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφu]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφv]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφz]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right w' _ (Ideal.subset_span (by simp)))
  let ι_k : ResidueField S →+* D := Ideal.Quotient.lift (maximalIdeal S) (π.comp φ) hker_φ
  have hι_res (s : S) : ι_k (residue S s) = π (φ s) := rfl
  let P : Polynomial (ResidueField S) :=
    ∑ k : Fin (m + 1), Polynomial.C (residue S (a k)) * Polynomial.X ^ k.1
  have hP_coeff (k : ℕ) :
      P.coeff k = if hk : k < m + 1 then residue S (a ⟨k, hk⟩) else 0 := by
    dsimp only [P]; rw [Polynomial.finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (m + 1))]
      · simp
      · intro b _ hbk
        have hne : b.1 ≠ k := fun h ↦ hbk (Fin.ext h)
        rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ by have := b.2; omega
  have hP_deg_le : P.natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hP_coeff]; exact dite_eq_right_iff.mpr fun h ↦ by omega
  have hP_eval : (P.map ι_k).eval (π w') = π ((u_f : S') * f') := by
    rw [huf'_eq, map_sum]; dsimp only [P]
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hι_res]
  have hz_bar_eq : π z' = (q.map ι_k).eval (π w') := by
    rw [hz'_eq, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
    dsimp only [q]; rw [Polynomial.eval₂_map]
    congr 1
  have hmem_pow : (P.map ι_k).eval (π w') ∈ Ideal.span {π z'} ^ m := by
    rw [hP_eval]
    have h1 : (u_f : S') * f' ∈ Ideal.span ({u', v', z'} : Set S') ^ m := by
      rw [hspan']; exact Ideal.mul_mem_left _ _ hf'
    have hmap : Ideal.map π (Ideal.span ({u', v', z'} : Set S') ^ m) ≤ Ideal.span {π z'} ^ m := by
      rw [Ideal.map_pow]; refine Ideal.pow_right_mono ?_ m
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, (hy | hy | hy), rfl⟩
      · rw [hy]
        have h0 : π u' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        rw [h0]; exact zero_mem _
      · rw [hy]
        have h0 : π v' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        rw [h0]; exact zero_mem _
      · rw [hy]; exact Ideal.subset_span rfl
    exact hmap (Ideal.mem_map_of_mem π h1)
  have hdvd : q ^ m ∣ P :=
    dvd_pow_of_eval_mem_span_pow ι_k hz_bar_ne hz_bar_span hq_irr hz_bar_eq P m hmem_pow
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hinit0 : initialForm hdim hspan m hf = 0 := by
      rw [hinit_eq]; dsimp only [P_S]; rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hc0 : residue S (a k) = 0 := by
        have := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) h0
        simp only [hP_coeff, k.2, ↓reduceDIte, Polynomial.coeff_zero] at this
        exact this
      simp [hc0]
    have hbot : directrix (0 : MvPolynomial (Fin 3) (ResidueField S)) = ⊥ :=
      le_antisymm ((mem_adjoin_linForm_iff 0 ⊥).mp (zero_mem _)) bot_le
    rw [hinit0, hbot, finrank_bot] at hdir2; omega
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hP_ne0
  rw [Polynomial.natDegree_pow] at hdeg_le
  have hq_deg1 : q.natDegree = 1 := by nlinarith
  obtain ⟨r, hr_eq⟩ := hdvd
  have hr_ne0 : r ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hr_eq, h0, mul_zero])
  have hr_deg0 : r.natDegree = 0 := by
    have h1 : P.natDegree = (q ^ m).natDegree + r.natDegree := by
      rw [hr_eq, Polynomial.natDegree_mul (pow_ne_zero m hq_irr.ne_zero) hr_ne0]
    rw [Polynomial.natDegree_pow, hq_deg1, mul_one] at h1
    omega
  set c : ResidueField S := r.coeff 0
  have hr_C : r = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hr_deg0
  set lam : ResidueField S := q.coeff 0
  have hq_eq : q = Polynomial.X + Polynomial.C lam := by
    ext j
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases j with _ | (_ | j)
    · simp only [Nat.one_ne_zero, ↓reduceIte, zero_add]; rfl
    · have := hq_monic.leadingCoeff
      rw [Polynomial.leadingCoeff, hq_deg1] at this; simp [this]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j + 2)]; simp
  have hP_form : P = Polynomial.C c * (Polynomial.X + Polynomial.C lam) ^ m := by
    rw [hr_eq, hr_C, hq_eq, mul_comm]
  have ha_coeff (k : Fin (m + 1)) :
      residue S (a k) = c * ((m.choose k.1 : ℕ) : ResidueField S) * lam ^ (m - k.1) := by
    have hc := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) hP_form
    simp only [hP_coeff, k.2, ↓reduceDIte] at hc
    rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff] at hc
    rw [Finset.sum_eq_single k.1] at hc
    · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        show Polynomial.C c * (Polynomial.X ^ k.1 * Polynomial.C (lam ^ (m - k.1)) *
          Polynomial.C ((m.choose k.1 : ℕ) : ResidueField S)) =
          Polynomial.C (c * ((m.choose k.1 : ℕ) : ResidueField S) * lam ^ (m - k.1)) *
            Polynomial.X ^ k.1 by simp only [Polynomial.C_mul]; ring,
        Polynomial.coeff_C_mul_X_pow] at hc
      simpa using hc
    · intro b _ hbk
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        show Polynomial.C c * (Polynomial.X ^ b * Polynomial.C (lam ^ (m - b)) *
          Polynomial.C ((m.choose b : ℕ) : ResidueField S)) =
          Polynomial.C (c * ((m.choose b : ℕ) : ResidueField S) * lam ^ (m - b)) *
            Polynomial.X ^ b by simp only [Polynomial.C_mul]; ring,
        Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbk
    · intro hnot; exact absurd (Finset.mem_range.mpr k.2) hnot
  let L_vec : Fin 3 → ResidueField S := ![lam, 0, 1]
  have hinit_pow : initialForm hdim hspan m hf = C c * (lipLinF L_vec) ^ m := by
    rw [hinit_eq]; dsimp only [P_S]; rw [map_sum]
    have hL_eq : lipLinF L_vec = X (2 : Fin 3) + C lam * X (0 : Fin 3) := by
      rw [linForm_eq, Fin.sum_univ_three]; simp [L_vec, add_comm]
    rw [hL_eq, add_pow (X (2 : Fin 3)) (C lam * X (0 : Fin 3)) m, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_C, map_pow, map_pow, map_X, map_X, ha_coeff k, mul_pow,
      map_mul, map_mul, map_pow, map_natCast]
    ring
  let W : Submodule (ResidueField S) (Fin 3 → ResidueField S) :=
    Submodule.span (ResidueField S) {L_vec}
  have hmemW : C c * (lipLinF L_vec) ^ m ∈
      Algebra.adjoin (ResidueField S) (lipLinF '' (W : Set (Fin 3 → ResidueField S))) := by
    let A := Algebra.adjoin (ResidueField S) (lipLinF '' (W : Set (Fin 3 → ResidueField S)))
    have h1 : C c ∈ A := by rw [← algebraMap_eq]; exact A.algebraMap_mem c
    have h2 : lipLinF L_vec ∈ A :=
      Algebra.subset_adjoin (Set.mem_image_of_mem lipLinF (Submodule.subset_span rfl))
    exact A.mul_mem h1 (A.pow_mem h2 m)
  have hdir_le1 :
      Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) ≤ 1 := by
    rw [hinit_pow]
    calc Module.finrank (ResidueField S) (directrix (C c * (lipLinF L_vec) ^ m))
        ≤ Module.finrank (ResidueField S) W :=
          Submodule.finrank_mono ((mem_adjoin_linForm_iff _ W).mp hmemW)
      _ ≤ ({L_vec} : Set (Fin 3 → ResidueField S)).toFinset.card :=
          finrank_span_le_card ({L_vec} : Set _)
      _ = 1 := by simp
  omega

end DirectrixAndCurveDrop

section FullPolyhedronChain

/-- A Hironaka-prepared polyhedron state of multiplicity `m` with `dim Dir = 1` initial form
`initialForm f = C initCoeff * X 2 ^ m`. -/
structure PreparedPolyhedronState (m : ℕ) : Type (u + 1) extends PolyhedronState.{u} m where
  /-- Leading coefficient of `in_m(f) = initCoeff * Z^m`. -/
  initCoeff : ResidueField ring
  hinit : initialForm hdim hspan m hf_m = C initCoeff * X 2 ^ m

/-- One permissible blowup chart transition covering ALL FIVE Hironaka polyhedron rows
(Rows 1–4 plus Row 5 translated `u`-chart for arbitrary monic irreducible `q` of degree `d ≥ 1`
and arbitrary re-preparation `z' ↦ z''`). -/
inductive FullPolyhedronStep {m : ℕ} (hm : 1 ≤ m) :
    PreparedPolyhedronState.{u} m → PreparedPolyhedronState.{u} m → Type (u + 1)
  | curveU (s s' : PreparedPolyhedronState.{u} m) (φ : s.ring →+* s'.ring)
      (hloc : IsLocalHom φ)
      (hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc))
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.u * s'.z)
      (hperm : s.f ∈ Ideal.span ({s.u, s.z} : Set s.ring) ^ m)
      (hf_eq : φ s.f = s'.u ^ m * s'.f) :
      FullPolyhedronStep hm s s'
  | curveV (s s' : PreparedPolyhedronState.{u} m) (φ : s.ring →+* s'.ring)
      (hloc : IsLocalHom φ)
      (hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc))
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.v * s'.z)
      (hperm : s.f ∈ Ideal.span ({s.v, s.z} : Set s.ring) ^ m)
      (hf_eq : φ s.f = s'.v ^ m * s'.f) :
      FullPolyhedronStep hm s s'
  | pointU (s s' : PreparedPolyhedronState.{u} m) (φ : s.ring →+* s'.ring)
      (hloc : IsLocalHom φ)
      (hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc))
      (z' : s'.ring) (hspan' : Ideal.span {s'.u, s'.v, z'} = maximalIdeal s'.ring)
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.u * s'.v) (hφz : φ s.z = s'.u * z')
      (hf_eq : φ s.f = s'.u ^ m * s'.f)
      (hbot_lt1 : bottomB s.hdim s.hspan s.f m < 1)
      (hsub_Δ : ∀ p, inNewtonPolyhedron s'.u s'.v s'.z s'.f m p →
        inNewtonPolyhedron s'.u s'.v z' s'.f m p) :
      FullPolyhedronStep hm s s'
  | pointV (s s' : PreparedPolyhedronState.{u} m) (φ : s.ring →+* s'.ring)
      (hloc : IsLocalHom φ)
      (hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc))
      (z' : s'.ring) (hspan' : Ideal.span {s'.u, s'.v, z'} = maximalIdeal s'.ring)
      (hφu : φ s.u = s'.v * s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.v * z')
      (hf_eq : φ s.f = s'.v ^ m * s'.f)
      (hleft_lt1 : leftmostA s.hdim s.hspan s.f m < 1)
      (hsub_Δ : ∀ p, inNewtonPolyhedron s'.u s'.v s'.z s'.f m p →
        inNewtonPolyhedron s'.u s'.v z' s'.f m p) :
      FullPolyhedronStep hm s s'
  | pointUTranslate (s s' : PreparedPolyhedronState.{u} m) (φ : s.ring →+* s'.ring)
      (hloc : IsLocalHom φ) (z' w' : s'.ring)
      (hspan' : Ideal.span {s'.u, s'.v, z'} = maximalIdeal s'.ring)
      (hres_gen : ∀ y : ResidueField s'.ring, ∃ h : Polynomial (ResidueField s.ring),
        (h.map (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc)).eval
          (residue s'.ring w') = y)
      (Q : Polynomial s.ring) (hQ_monic : Q.Monic)
      (hq_irr : Irreducible (Q.map (residue s.ring)))
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.u * w') (hφz : φ s.z = s'.u * z')
      (hv'_eq : s'.v = (Q.map φ).eval w')
      (hf_eq : φ s.f = s'.u ^ m * s'.f)
      (hleft_lt1 : leftmostA s.hdim s.hspan s.f m < 1)
      (hsub_Δ : ∀ p, inNewtonPolyhedron s'.u s'.v s'.z s'.f m p →
        inNewtonPolyhedron s'.u s'.v z' s'.f m p) :
      FullPolyhedronStep hm s s'

private lemma prod_lex_fst_le {a b c d : ℕ}
    (h : Prod.Lex (· < ·) (· < ·) (a, b) (c, d)) : a ≤ c := by
  cases h with
  | left _ _ hlt => exact hlt.le
  | right _ _ => exact le_rfl

/-- Every Row 1–5 transition is non-increasing on `leftmostBNat`. -/
theorem fullPolyhedronStep_leftmostBNat_le {m : ℕ} {hm : 1 ≤ m}
    {s s' : PreparedPolyhedronState.{u} m} (hstep : FullPolyhedronStep hm s s') :
    leftmostBNat s'.hdim s'.hspan s'.f m ≤ leftmostBNat s.hdim s.hspan s.f m := by
  cases hstep with
  | curveU φ hloc hsurj hφu hφv hφz hperm hf_eq =>
    have _ : IsLocalHom φ := hloc
    exact prod_lex_fst_le (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.curveU (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj hφu hφv hφz hperm hf_eq)).2
  | curveV φ hloc hsurj hφu hφv hφz hperm hf_eq =>
    have _ : IsLocalHom φ := hloc
    exact prod_lex_fst_le (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.curveV (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj hφu hφv hφz hperm hf_eq)).2
  | pointU φ hloc hsurj z' hspan' hφu hφv hφz hf_eq hbot_lt1 hsub_Δ =>
    have _ : IsLocalHom φ := hloc
    exact prod_lex_fst_le (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.pointU (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj z' hspan' hφu hφv hφz hf_eq hbot_lt1 hsub_Δ)).2
  | pointV φ hloc hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ =>
    have _ : IsLocalHom φ := hloc
    exact prod_lex_fst_le (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.pointV (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ)).2
  | pointUTranslate φ hloc z' w' hspan' hres_gen Q hQ_monic hq_irr hφu hφv hφz hv'_eq hf_eq
      hleft_lt1 hsub_Δ =>
    have _ : IsLocalHom φ := hloc
    exact (pointBlowup_u_translate_prepared_leftmostB_le s.hdim s'.hdim s.hspan hspan' s'.hspan
      φ hres_gen hm hQ_monic hq_irr hφu hφv hφz hv'_eq s.hf_m s'.hf_m hf_eq s.hprep s.hreg
      s.hinit hleft_lt1 hsub_Δ).2.2.2.1

/-- Predicate stating that a Row 1–5 step does not stall on a degree-1 rational translation with
unchanged `leftmostBNat`. Every Row 1–4 step, every Row 5 residue-extension step (`deg q ≥ 2`),
and every Row 5 step strictly dropping `leftmostBNat` satisfies this predicate. -/
def FullPolyhedronStep.NonStalling {m : ℕ} {hm : 1 ≤ m}
    {s s' : PreparedPolyhedronState.{u} m} (hstep : FullPolyhedronStep hm s s') : Prop :=
  match hstep with
  | .curveU .. => True
  | .curveV .. => True
  | .pointU .. => True
  | .pointV .. => True
  | .pointUTranslate _ _ _ _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ =>
      2 ≤ (Q.map (residue s.ring)).natDegree ∨
        leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m

/-- Every non-stalling Row 1–5 step strictly decreases the well-founded lexicographic pair
`(leftmostBNat, bottomANat)` on `ℕ × ℕ`. -/
theorem fullPolyhedronStep_lex_lt_of_non_stalling {m : ℕ} {hm : 1 ≤ m}
    {s s' : PreparedPolyhedronState.{u} m} {hstep : FullPolyhedronStep hm s s'}
    (hns : hstep.NonStalling) :
    Prod.Lex (· < ·) (· < ·)
      (leftmostBNat s'.hdim s'.hspan s'.f m, bottomANat s'.hdim s'.hspan s'.f m)
      (leftmostBNat s.hdim s.hspan s.f m, bottomANat s.hdim s.hspan s.f m) := by
  cases hstep with
  | curveU φ hloc hsurj hφu hφv hφz hperm hf_eq =>
    have _ : IsLocalHom φ := hloc
    exact (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.curveU (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj hφu hφv hφz hperm hf_eq)).2
  | curveV φ hloc hsurj hφu hφv hφz hperm hf_eq =>
    have _ : IsLocalHom φ := hloc
    exact (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.curveV (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj hφu hφv hφz hperm hf_eq)).2
  | pointU φ hloc hsurj z' hspan' hφu hφv hφz hf_eq hbot_lt1 hsub_Δ =>
    have _ : IsLocalHom φ := hloc
    exact (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.pointU (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj z' hspan' hφu hφv hφz hf_eq hbot_lt1 hsub_Δ)).2
  | pointV φ hloc hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ =>
    have _ : IsLocalHom φ := hloc
    exact (permissibleStep_measure_lt (hm := hm)
      (PermissiblePolyhedronStep.pointV (hm := hm) s.toPolyhedronState s'.toPolyhedronState
        φ hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ)).2
  | pointUTranslate φ hloc z' w' hspan' hres_gen Q hQ_monic hq_irr hφu hφv hφz hv'_eq hf_eq
      hleft_lt1 hsub_Δ =>
    have _ : IsLocalHom φ := hloc
    rcases hns with hdeg2 | hlt
    · have hrow5 := pointBlowup_u_translate_prepared_leftmostB_le s.hdim s'.hdim s.hspan hspan'
        s'.hspan φ hres_gen hm hQ_monic hq_irr hφu hφv hφz hv'_eq s.hf_m s'.hf_m hf_eq s.hprep
        s.hreg s.hinit hleft_lt1 hsub_Δ
      exact Prod.Lex.left _ _ (hrow5.2.2.2.2 hdeg2).2
    · exact Prod.Lex.left _ _ hlt

/-- **Well-Founded Termination for Non-Stalling Rows 1–5 Chains**:
there is NO infinite sequence of Rows 1–5 steps (all characteristics, all residue-field
extensions `d ≥ 2`, and all `d = 1` translations dropping `leftmostBNat`). -/
theorem no_infinite_non_stalling_polyhedron_chain {m : ℕ} (hm : 1 ≤ m)
    (seq : ℕ → PreparedPolyhedronState.{u} m)
    (hsteps : ∀ k : ℕ, ∃ h : FullPolyhedronStep hm (seq k) (seq (k + 1)), h.NonStalling) :
    False := by
  let inv : ℕ → ℕ × ℕ := fun k ↦
    (leftmostBNat (seq k).hdim (seq k).hspan (seq k).f m,
      bottomANat (seq k).hdim (seq k).hspan (seq k).f m)
  have hdec : ∀ k : ℕ, Prod.Lex (· < ·) (· < ·) (inv (k + 1)) (inv k) := fun k ↦ by
    obtain ⟨h, hns⟩ := hsteps k
    exact fullPolyhedronStep_lex_lt_of_non_stalling hns
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ := hwf.has_min (Set.range inv) ⟨inv 0, 0, rfl⟩
  exact hmin (inv (k + 1)) ⟨k + 1, rfl⟩ (hdec k)

/-- **Exact Stabilization Characterization for Unrestricted Rows 1–5 Chains**:
in ANY infinite chain of unrestricted Rows 1–5 steps (allowing arbitrary `d ≥ 1` translations),
`leftmostBNat` stabilizes from some index `N` onward, and past `N` there are infinitely many
stalling degree-1 rational translations (`deg q = 1` with unchanged `leftmostBNat`). -/
theorem fullPolyhedronChain_eventually_stalling_deg_one {m : ℕ} (hm : 1 ≤ m)
    (seq : ℕ → PreparedPolyhedronState.{u} m)
    (hsteps : ∀ k : ℕ, FullPolyhedronStep hm (seq k) (seq (k + 1))) :
    ∃ N : ℕ, (∀ k ≥ N,
      leftmostBNat (seq (k + 1)).hdim (seq (k + 1)).hspan (seq (k + 1)).f m =
        leftmostBNat (seq k).hdim (seq k).hspan (seq k).f m) ∧
      (∀ K ≥ N, ∃ k ≥ K, ¬ (hsteps k).NonStalling) := by
  classical
  let B : ℕ → ℕ := fun k ↦ leftmostBNat (seq k).hdim (seq k).hspan (seq k).f m
  have hB_anti : ∀ k : ℕ, B (k + 1) ≤ B k := fun k ↦
    fullPolyhedronStep_leftmostBNat_le (hsteps k)
  have hB_le : ∀ a b : ℕ, a ≤ b → B b ≤ B a := fun a b hab ↦ by
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hB_anti b).trans (ih (Nat.lt_succ_iff.mp hlt))
  have hex_min : ∃ N : ℕ, ∀ k : ℕ, B N ≤ B k := by
    let S_vals : Set ℕ := Set.range B
    have hne : S_vals.Nonempty := ⟨B 0, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.sInf_mem hne
    exact ⟨N, fun k ↦ hN.symm ▸ Nat.sInf_le ⟨k, rfl⟩⟩
  obtain ⟨N, hN_min⟩ := hex_min
  refine ⟨N, fun k hk ↦ show B (k + 1) = B k from
      le_antisymm (hB_anti k) ((hB_le N k hk).trans (hN_min (k + 1))), ?_⟩
  intro K hKN
  by_contra hall
  push Not at hall
  exact no_infinite_non_stalling_polyhedron_chain hm (fun i ↦ seq (K + i)) fun i ↦
    ⟨hsteps (K + i), hall (K + i) (Nat.le_add_right K i)⟩

end FullPolyhedronChain

section UnifiedHypersurfaceChain

/-- A local hypersurface state of multiplicity `m ≥ 1` in the `dim Dir ≥ 2` regime. -/
structure HighTauState (m : ℕ) : Type (u + 1) where
  /-- The 3D regular local ring. -/
  ring : Type u
  [commRing : CommRing ring]
  [isReg : IsRegularLocalRing ring]
  hdim : ringKrullDim ring = 3
  /-- First regular parameter `u`. -/
  u : ring
  /-- Second regular parameter `v`. -/
  v : ring
  /-- Third regular parameter `z`. -/
  z : ring
  /-- Local hypersurface equation `f`. -/
  f : ring
  hspan : Ideal.span {u, v, z} = maximalIdeal ring
  hf : f ∈ maximalIdeal ring ^ m
  hf_not : f ∉ maximalIdeal ring ^ (m + 1)
  htau : 2 ≤ Module.finrank (ResidueField ring) (directrix (initialForm hdim hspan m hf))

attribute [instance] HighTauState.commRing HighTauState.isReg

/-- A general local hypersurface state of multiplicity `m ≥ 1` in a 3D regular local ring,
either in the `dim Dir = 1` Hironaka-prepared polyhedron regime or in the `dim Dir ≥ 2` regime. -/
inductive LocalHypersurfaceState : Type (u + 1)
  | prepared (m : ℕ) (hm : 1 ≤ m) (s : PreparedPolyhedronState.{u} m) : LocalHypersurfaceState
  | highTau (m : ℕ) (hm : 1 ≤ m) (s : HighTauState.{u} m) : LocalHypersurfaceState

/-- The multiplicity `m ≥ 1` of a `LocalHypersurfaceState`. -/
def LocalHypersurfaceState.mult : LocalHypersurfaceState.{u} → ℕ
  | .prepared m _ _ => m
  | .highTau m _ _ => m

@[simp] theorem LocalHypersurfaceState.mult_prepared (m : ℕ) (hm : 1 ≤ m)
    (s : PreparedPolyhedronState.{u} m) :
    (LocalHypersurfaceState.prepared m hm s).mult = m := rfl

@[simp] theorem LocalHypersurfaceState.mult_highTau (m : ℕ) (hm : 1 ≤ m)
    (s : HighTauState.{u} m) :
    (LocalHypersurfaceState.highTau m hm s).mult = m := rfl

/-- A unified local hypersurface blowup transition: either the multiplicity strictly drops
(covering `dim Dir = 3` point blowups, `dim Dir = 2` permissible curve blowups, and any
polyhedron exit), or the state remains at multiplicity `m` via a non-stalling Row 1–5
polyhedron step. -/
inductive LocalHypersurfaceStep :
    LocalHypersurfaceState.{u} → LocalHypersurfaceState.{u} → Prop
  | multDrop (s s' : LocalHypersurfaceState.{u}) (hlt : s'.mult < s.mult) :
      LocalHypersurfaceStep s s'
  | polyhedronStep {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m}
      (hstep : FullPolyhedronStep hm s s') (hns : hstep.NonStalling) :
      LocalHypersurfaceStep (.prepared m hm s) (.prepared m hm s')

/-- The well-founded triple invariant `(m, leftmostBNat, bottomANat)` (with `(m, 0, 0)` in the
`highTau` regime) for `LocalHypersurfaceState`. -/
noncomputable def LocalHypersurfaceState.measure : LocalHypersurfaceState.{u} → ℕ × ℕ × ℕ
  | .prepared m _ s =>
      (m, leftmostBNat s.hdim s.hspan s.f m, bottomANat s.hdim s.hspan s.f m)
  | .highTau m _ _ => (m, 0, 0)

@[simp] theorem LocalHypersurfaceState.measure_prepared (m : ℕ) (hm : 1 ≤ m)
    (s : PreparedPolyhedronState.{u} m) :
    (LocalHypersurfaceState.prepared m hm s).measure =
      (m, leftmostBNat s.hdim s.hspan s.f m, bottomANat s.hdim s.hspan s.f m) := rfl

@[simp] theorem LocalHypersurfaceState.measure_highTau (m : ℕ) (hm : 1 ≤ m)
    (s : HighTauState.{u} m) :
    (LocalHypersurfaceState.highTau m hm s).measure = (m, 0, 0) := rfl

/-- Every `LocalHypersurfaceStep` strictly decreases `measure` in the well-founded lexicographic
order on `ℕ × ℕ × ℕ`. -/
theorem localHypersurfaceStep_measure_lt {s s' : LocalHypersurfaceState.{u}}
    (hstep : LocalHypersurfaceStep s s') :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) s'.measure s.measure := by
  cases hstep with
  | multDrop _ _ hlt =>
    cases s <;> cases s' <;> exact Prod.Lex.left _ _ hlt
  | polyhedronStep _ hns =>
    exact Prod.Lex.right _ (fullPolyhedronStep_lex_lt_of_non_stalling hns)

/-- **Unified Local Hypersurface Chain Termination**:
there is NO infinite sequence of `LocalHypersurfaceStep` transitions (combining multiplicity
drops from `dim Dir = 3` point blowups / `dim Dir = 2` curve blowups with all non-stalling
Rows 1–5 `dim Dir = 1` polyhedron transitions). -/
theorem no_infinite_local_hypersurface_chain (seq : ℕ → LocalHypersurfaceState.{u})
    (hsteps : ∀ k : ℕ, LocalHypersurfaceStep (seq k) (seq (k + 1))) : False := by
  let R : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
  have hwf : WellFounded R :=
    WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have hdec : ∀ k : ℕ, R (seq (k + 1)).measure (seq k).measure := fun k ↦
    localHypersurfaceStep_measure_lt (hsteps k)
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ :=
    hwf.has_min (Set.range fun i ↦ (seq i).measure) ⟨(seq 0).measure, 0, rfl⟩
  exact hmin (seq (k + 1)).measure ⟨k + 1, rfl⟩ (hdec k)

end UnifiedHypersurfaceChain

end AlgebraicGeometry
