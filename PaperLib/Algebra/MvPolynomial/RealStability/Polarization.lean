module

public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Real-Stable Closure, Walsh Polarization, and Multiaffine Lieb–Sokal Contraction

This module establishes the foundational closure operations and differential-polarization tools for
**real-stable multivariate polynomials** (`MvPolynomial.IsRealStable`), all proved under standard
Lean axioms:
1. **Walsh's Coincidence Disc Lemma** on the open upper half-plane
   (`PaperLib.Polynomial.eval_add_sub_div_mul_derivative_ne_zero`).
2. **Closure properties and univariate equivalence** (`PaperLib.MvPolynomial.IsRealStable.rename`,
   `PaperLib.MvPolynomial.isRealStable_rename_equiv`,
   `PaperLib.MvPolynomial.IsRealStable.shiftReal`,
   `PaperLib.MvPolynomial.IsRealStable.smul_real`,
   `PaperLib.MvPolynomial.IsRealStable.evalZeroAt`,
   `PaperLib.MvPolynomial.IsRealStable.evalReal`, `PaperLib.MvPolynomial.IsRealStable.pderiv`,
   `PaperLib.MvPolynomial.IsRealStable.splits_aeval_X`, and
   `PaperLib.Polynomial.splits_iff_isRealStable_aeval_X`).
3. **One-step Walsh polarization** (`PaperLib.MvPolynomial.IsRealStable.walshPolarizeStep`) and
   **multiaffine Lieb–Sokal contraction**
   (`PaperLib.MvPolynomial.IsRealStable.sub_pderiv_pderiv_of_degreeOf_le_one`,
   `PaperLib.MvPolynomial.IsRealStable.liebSokalStep`).

## Main definitions

- `PaperLib.MvPolynomial.evalCoordPoly`: univariate complex polynomial obtained by varying one
  coordinate while freezing all other coordinates.

## Main results

- `PaperLib.Polynomial.eval_add_sub_div_mul_derivative_ne_zero`: Walsh's coincidence disc lemma.
- `PaperLib.MvPolynomial.IsRealStable.rename`, `PaperLib.MvPolynomial.isRealStable_rename_equiv`,
  `PaperLib.MvPolynomial.IsRealStable.shiftReal`, `PaperLib.MvPolynomial.IsRealStable.smul_real`,
  `PaperLib.MvPolynomial.IsRealStable.evalZeroAt`, `PaperLib.MvPolynomial.IsRealStable.evalReal`,
  `PaperLib.MvPolynomial.IsRealStable.pderiv`.
- `PaperLib.MvPolynomial.IsRealStable.splits_aeval_X`,
  `PaperLib.Polynomial.splits_iff_isRealStable_aeval_X`.
- `PaperLib.MvPolynomial.IsRealStable.walshPolarizeStep`: one-step Walsh polarization
  preservation.
- `PaperLib.MvPolynomial.IsRealStable.sub_pderiv_pderiv_of_degreeOf_le_one`,
  `PaperLib.MvPolynomial.IsRealStable.liebSokalStep`: Lieb–Sokal contraction `1 - ∂_w ∂_y`.

## References

- Julius Borcea and Petter Brändén, *The Lee–Yang and Pólya–Schur programs. I. Linear operators
  preserving stability*, Inventiones Mathematicae 177 (2009), no. 3, 541–569,
  DOI `10.1007/s00222-009-0189-3`.
- David G. Wagner, *Multivariate stable polynomials: theory and applications*, Bulletin of the
  American Mathematical Society 48 (2010), no. 1, 53–84, DOI `10.1090/s0273-0979-2010-01321-5`.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  DOI `10.1093/oso/9780198534938.001.0001`.
- Morris Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  DOI `10.1090/surv/003`.
-/

public section

open scoped Polynomial

/-! ### 1. Univariate Walsh Coincidence Disc Lemma and Upper-Half-Plane Helpers -/

namespace PaperLib.Polynomial

private lemma multiset_mul_sum {α : Type*} [Semiring α] (c : α) (s : Multiset α) :
    c * s.sum = (s.map (c * ·)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [mul_add, ih]

private lemma multiset_add_map_sum {α : Type*} (s : Multiset α) (f₁ f₂ : α → ℂ) :
    (s.map f₁).sum + (s.map f₂).sum = (s.map fun x ↦ f₁ x + f₂ x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]; ring

private lemma multiset_sub_map_sum {α : Type*} (s : Multiset α) (f₁ f₂ : α → ℂ) :
    (s.map f₁).sum - (s.map f₂).sum = (s.map fun x ↦ f₁ x - f₂ x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]; ring

private lemma multiset_norm_sum_le (s : Multiset ℂ) :
    ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    linarith [norm_add_le a s.sum, ih]

private lemma multiset_sum_map_le_const {α : Type*} (s : Multiset α) (f : α → ℝ) (B : ℝ)
    (hB : ∀ x ∈ s, f x ≤ B) : (s.map f).sum ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have ha := hB a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hB x (Multiset.mem_cons_of_mem hx)
    linarith

/-- The imaginary part of a multiset sum of lower-half-plane complex numbers is nonpositive. -/
lemma multiset_im_sum_nonpos (s : Multiset ℂ) (hs : ∀ z ∈ s, z.im ≤ 0) :
    s.sum.im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Complex.add_im]
    exact add_nonpos (hs a (Multiset.mem_cons_self a s))
      (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))

private lemma splits_real_of_upper_ne_zero {q : ℝ[X]} (hq : q ≠ 0)
    (hupper : ∀ z : ℂ, 0 < z.im → (q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    q.Splits := by
  let qC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hqC_ne : qC ≠ 0 := _root_.Polynomial.map_ne_zero hq
  have hall_real : ∀ w ∈ qC.roots, w.im = 0 := fun w hw ↦ by
    have hev : qC.eval w = 0 := (_root_.Polynomial.mem_roots hqC_ne).mp hw
    by_contra him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hconj : qC.eval (starRingEnd ℂ w) = 0 := by
        have hmap := _root_.Polynomial.hom_eval₂ q (algebraMap ℝ ℂ) (starRingEnd ℂ) w
        rw [show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ by ext r; simp] at hmap
        rw [show qC = q.map (algebraMap ℝ ℂ) from rfl, _root_.Polynomial.eval_map] at hev ⊢
        rw [← hmap, hev, map_zero]
      exact hupper (starRingEnd ℂ w) (by simp [hneg]) hconj
    · exact hupper w hpos hev
  rw [_root_.Polynomial.splits_iff_card_roots]
  have hCcard : qC.roots.card = q.natDegree := by
    have h1 := _root_.Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits qC)
    rwa [_root_.Polynomial.natDegree_map_eq_of_injective hinj] at h1
  have hR_le : qC.roots.map Complex.re ≤ q.roots := by
    rw [Multiset.le_iff_count]; intro r; rw [Multiset.count_map]
    have hfilt : Multiset.filter (fun w : ℂ ↦ r = w.re) qC.roots =
        Multiset.filter (fun w : ℂ ↦ (r : ℂ) = w) qC.roots :=
      Multiset.filter_congr fun w hw ↦
        ⟨fun hr ↦ Complex.ext (by simpa using hr) (by simp [hall_real w hw]),
         fun hw' ↦ by rw [← hw']; simp⟩
    rw [hfilt, show (Multiset.filter (fun w : ℂ ↦ (r : ℂ) = w) qC.roots).card =
        Multiset.count (r : ℂ) qC.roots by simp [Multiset.count_eq_card_filter_eq, eq_comm],
      _root_.Polynomial.count_roots, _root_.Polynomial.count_roots]
    exact (_root_.Polynomial.eq_rootMultiplicity_map hinj r (p := q)).symm.le
  exact le_antisymm (_root_.Polynomial.card_roots' q) (by
    have := Multiset.card_le_card hR_le
    rwa [Multiset.card_map, hCcard] at this)

/-- **Walsh's Coincidence Disc Lemma**: if `1 ≤ d` and `g : ℂ[X]` is a nonzero complex polynomial
of degree at most `d` with no roots in the open upper half-plane `{z : ℂ | 0 < z.im}`, then
`g.eval w + (w' - w) / d * g.derivative.eval w ≠ 0` for all `w, w'` with positive imaginary
part. -/
theorem eval_add_sub_div_mul_derivative_ne_zero {d : ℕ} (hd : 1 ≤ d) {g : ℂ[X]} (hg0 : g ≠ 0)
    (hdeg : g.degree ≤ (d : WithBot ℕ)) (hupper : ∀ z : ℂ, 0 < z.im → g.eval z ≠ 0)
    {w w' : ℂ} (hw : 0 < w.im) (hw' : 0 < w'.im) :
    g.eval w + (w' - w) / (d : ℂ) * g.derivative.eval w ≠ 0 := by
  have hgw : g.eval w ≠ 0 := hupper w hw
  by_cases hww : w' = w
  · subst hww; simp [hgw]
  · intro hzero
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog0 : (d : ℂ) + (w' - w) * (g.derivative.eval w / g.eval w) = 0 := by
      have h1 :
          (d : ℂ) * (g.eval w + (w' - w) / (d : ℂ) * g.derivative.eval w) / g.eval w = 0 := by
        rw [hzero, mul_zero, zero_div]
      calc (d : ℂ) + (w' - w) * (g.derivative.eval w / g.eval w)
          = (d : ℂ) * (g.eval w + (w' - w) / (d : ℂ) * g.derivative.eval w) / g.eval w := by
            field_simp [hd_ne, hgw]
        _ = 0 := h1
    rw [(IsAlgClosed.splits g).eval_derivative_div_eval_of_ne_zero hgw,
      multiset_mul_sum, Multiset.map_map] at hlog0
    set m := g.natDegree
    have hm_le : m ≤ d := _root_.Polynomial.natDegree_le_iff_degree_le.mpr hdeg
    have hcard : g.roots.card = m :=
      _root_.Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits g)
    have hroot_im : ∀ ζ ∈ g.roots, ζ.im ≤ 0 := fun ζ hζ ↦ by
      by_contra hpos
      exact hupper ζ (not_le.mp hpos) ((_root_.Polynomial.mem_roots hg0).mp hζ)
    have hw_sub_ne : ∀ ζ ∈ g.roots, w - ζ ≠ 0 := fun ζ hζ h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.zero_im] at him
      linarith [hroot_im ζ hζ]
    have hsum_mobius : (m : ℂ) +
        (g.roots.map ((fun x ↦ (w' - w) * x) ∘ fun z ↦ 1 / (w - z))).sum =
        (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ)).sum := by
      have hm_eq : (m : ℂ) = (g.roots.map fun _ ↦ (1 : ℂ)).sum := by simp [hcard]
      rw [hm_eq, multiset_add_map_sum]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ hζ ↦ ?_)
      dsimp only [Function.comp_apply]
      have hne := hw_sub_ne ζ hζ
      field_simp [hne]; ring
    have hd_split : (d : ℂ) = ((d - m : ℕ) : ℂ) + (m : ℂ) := by
      exact_mod_cast (Nat.sub_add_cancel hm_le).symm
    rw [hd_split, add_assoc, hsum_mobius] at hlog0
    let wbar : ℂ := starRingEnd ℂ w
    have hwbar_ne : w - wbar ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [wbar, Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
      linarith
    let c₀ : ℂ := (w' - wbar) / (w - wbar)
    let R₀ : ℝ := ‖w' - w‖ / ‖w - wbar‖
    have hshift : (((d - m : ℕ) : ℂ) + (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ)).sum) -
        (d : ℂ) * c₀ =
        ((d - m : ℕ) : ℂ) * (1 - c₀) +
          (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).sum := by
      have hc_sum : (g.roots.map fun _ ↦ c₀).sum = (m : ℂ) * c₀ := by simp [hcard]
      have hmap_sub : (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).sum =
          (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ)).sum - (m : ℂ) * c₀ := by
        rw [← hc_sum, multiset_sub_map_sum]
      rw [hmap_sub, hd_split]; ring
    have h1_norm : ‖1 - c₀‖ = R₀ := by
      have hid : 1 - c₀ = -(w' - w) / (w - wbar) := by
        dsimp [c₀]; field_simp [hwbar_ne]; ring
      rw [hid, norm_div, norm_neg]
    have hterm_norm : ∀ ζ ∈ g.roots, ‖(w' - ζ) / (w - ζ) - c₀‖ ≤ R₀ := fun ζ hζ ↦ by
      have hne := hw_sub_ne ζ hζ
      have hid : (w' - ζ) / (w - ζ) - c₀ =
          ((w' - w) / (w - wbar)) * ((ζ - wbar) / (w - ζ)) := by
        dsimp [c₀]; field_simp [hne, hwbar_ne]; ring
      rw [hid, norm_mul, norm_div, norm_div]
      change R₀ * (‖ζ - wbar‖ / ‖w - ζ‖) ≤ R₀
      have hR₀_nn : 0 ≤ R₀ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : ‖ζ - wbar‖ ^ 2 ≤ ‖w - ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [wbar, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        nlinarith [hroot_im ζ hζ, hw]
      have hle_norm : ‖ζ - wbar‖ ≤ ‖w - ζ‖ := by
        nlinarith [norm_nonneg (ζ - wbar), norm_nonneg (w - ζ)]
      have hpos_den : 0 < ‖w - ζ‖ := norm_pos_iff.mpr hne
      have hdiv_le : ‖ζ - wbar‖ / ‖w - ζ‖ ≤ 1 := (div_le_one hpos_den).mpr hle_norm
      nlinarith
    have hsum_norm : ‖(g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).sum‖ ≤ (m : ℝ) * R₀ := by
      calc ‖(g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).sum‖
          ≤ ((g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).map norm).sum :=
            multiset_norm_sum_le _
        _ = (g.roots.map fun ζ ↦ ‖(w' - ζ) / (w - ζ) - c₀‖).sum := by rw [Multiset.map_map]; rfl
        _ ≤ (g.roots.card : ℝ) * R₀ := multiset_sum_map_le_const g.roots _ R₀ hterm_norm
        _ = (m : ℝ) * R₀ := by rw [hcard]
    have htot_le : ‖(d : ℂ) * c₀‖ ≤ (d : ℝ) * R₀ := by
      have h0 : ‖(((d - m : ℕ) : ℂ) + (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ)).sum) -
          (d : ℂ) * c₀‖ = ‖(d : ℂ) * c₀‖ := by rw [hlog0, zero_sub, norm_neg]
      rw [← h0, hshift]
      calc ‖((d - m : ℕ) : ℂ) * (1 - c₀) +
              (g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).sum‖
          ≤ ‖((d - m : ℕ) : ℂ) * (1 - c₀)‖ +
              ‖(g.roots.map fun ζ ↦ (w' - ζ) / (w - ζ) - c₀).sum‖ := norm_add_le _ _
        _ ≤ ((d - m : ℕ) : ℝ) * R₀ + (m : ℝ) * R₀ := by
            rw [norm_mul, Complex.norm_natCast, h1_norm]; linarith
        _ = (d : ℝ) * R₀ := by
            have hdm : ((d - m : ℕ) : ℝ) + (m : ℝ) = (d : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hm_le
            rw [← add_mul, hdm]
    have hstrict_sq : ‖w' - w‖ ^ 2 < ‖w' - wbar‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [wbar, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [hw, hw']
    have hstrict_norm : ‖w' - w‖ < ‖w' - wbar‖ := by
      by_contra hge; push Not at hge
      have : ‖w' - wbar‖ ^ 2 ≤ ‖w' - w‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hge
      linarith
    have hR₀_lt : R₀ < ‖c₀‖ := by
      dsimp [R₀, c₀]
      rw [norm_div]
      exact div_lt_div_of_pos_right hstrict_norm (norm_pos_iff.mpr hwbar_ne)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdc_norm : ‖(d : ℂ) * c₀‖ = (d : ℝ) * ‖c₀‖ := by rw [norm_mul, Complex.norm_natCast]
    linarith [mul_lt_mul_of_pos_left hR₀_lt hd_pos]

end PaperLib.Polynomial

/-! ### 2. Closure Properties and Univariate Real-Rootedness Bridge -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section Closure

/-- Variable renaming (including variable identification and dummy-variable insertion) preserves
real stability. -/
theorem IsRealStable.rename {σ τ : Type*} (φ : σ → τ) {p : _root_.MvPolynomial σ ℝ}
    (hp : p.IsRealStable) : (_root_.MvPolynomial.rename φ p).IsRealStable := by
  by_cases hr : _root_.MvPolynomial.rename φ p = 0
  · exact Or.inl hr
  · right
    have hp0 : p ≠ 0 := by rintro rfl; exact hr (map_zero _)
    have hp_nz := hp.resolve_left hp0
    intro z hz
    rw [aeval_rename]
    exact hp_nz (z ∘ φ) fun i ↦ hz (φ i)

/-- Renaming along a bijection of variable index types is an exact equivalence on
`MvPolynomial.IsRealStable`. -/
theorem isRealStable_rename_equiv {σ τ : Type*} (e : σ ≃ τ) (p : _root_.MvPolynomial σ ℝ) :
    (_root_.MvPolynomial.rename e p).IsRealStable ↔ p.IsRealStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsRealStable.rename e h⟩
  have hback := IsRealStable.rename e.symm h
  rwa [rename_rename, e.symm_comp_self, rename_id] at hback

/-- Real translation `X i ↦ X i + C (c i)` preserves real stability. -/
theorem IsRealStable.shiftReal {σ : Type*} (c : σ → ℝ) {p : _root_.MvPolynomial σ ℝ}
    (hp : p.IsRealStable) : (aeval (fun i ↦ X i + C (c i)) p).IsRealStable := by
  let q := aeval (fun i : σ ↦ X i + C (c i)) p
  by_cases hq : q = 0
  · exact Or.inl hq
  · right
    have hp0 : p ≠ 0 := by rintro rfl; exact hq (map_zero _)
    have hp_nz := hp.resolve_left hp0
    intro z hz
    have hev : aeval z q = aeval (fun i ↦ z i + (c i : ℂ)) p := by
      have h : (aeval z).comp (aeval (fun i : σ ↦ X i + C (c i))) =
          aeval (fun i ↦ z i + (c i : ℂ)) :=
        _root_.MvPolynomial.algHom_ext fun i ↦ by simp
      exact AlgHom.congr_fun h p
    rw [hev]
    exact hp_nz _ fun i ↦ by simpa using hz i

/-- Multiplication by any real scalar preserves real stability. -/
theorem IsRealStable.smul_real {σ : Type*} (a : ℝ) {p : _root_.MvPolynomial σ ℝ}
    (hp : p.IsRealStable) : (a • p).IsRealStable := by
  rw [Algebra.smul_def, algebraMap_eq]
  exact (isRealStable_C a).mul hp

private lemma exists_equiv_fin_last {σ : Type*} [Finite σ] (i₀ : σ) :
    ∃ (m : ℕ) (e : σ ≃ Fin (m + 1)), e i₀ = Fin.last m := by
  classical
  cases nonempty_fintype σ
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let m : ℕ := Fintype.card σ - 1
  have hm : Fintype.card σ = m + 1 := (Nat.sub_add_cancel hpos).symm
  let e₀ : σ ≃ Fin (m + 1) := (Fintype.equivFin σ).trans (finCongr hm)
  exact ⟨m, e₀.trans (Equiv.swap (e₀ i₀) (Fin.last m)), by simp⟩

/-- Equivariance of `MvPolynomial.pderiv` under variable renaming by an equivalence. -/
lemma rename_pderiv_equiv {σ τ : Type*} (e : σ ≃ τ) (i : σ) (p : _root_.MvPolynomial σ ℝ) :
    _root_.MvPolynomial.rename e (_root_.MvPolynomial.pderiv i p) =
      _root_.MvPolynomial.pderiv (e i) (_root_.MvPolynomial.rename e p) := by
  classical
  induction p using _root_.MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [_root_.MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    conv_rhs => rw [map_mul, _root_.MvPolynomial.pderiv_mul]
    rw [rename_X, hp]
    congr 2
    rw [_root_.MvPolynomial.pderiv_X, _root_.MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp
    · have he : e j ≠ e i := fun h ↦ hji (e.injective h)
      simp [hji, he]

/-- Setting any variable `i₀` of a finite-variable real-stable polynomial to `0` preserves real
stability. -/
theorem IsRealStable.evalZeroAt {σ : Type*} [Finite σ] [DecidableEq σ] (i₀ : σ)
    {p : _root_.MvPolynomial σ ℝ} (hp : p.IsRealStable) :
    (aeval (Function.update X i₀ (0 : _root_.MvPolynomial σ ℝ)) p).IsRealStable := by
  obtain ⟨m, e, hei₀⟩ := exists_equiv_fin_last i₀
  have hrs_last :
      (_root_.MvPolynomial.evalLastZero (_root_.MvPolynomial.rename e p)).IsRealStable :=
    @_root_.MvPolynomial.IsRealStable.evalLastZero m (_root_.MvPolynomial.rename e p)
      (IsRealStable.rename e hp)
  have hrs_back := IsRealStable.rename (fun j : Fin m ↦ e.symm j.castSucc) hrs_last
  have heq : _root_.MvPolynomial.rename (fun j : Fin m ↦ e.symm j.castSucc)
      (_root_.MvPolynomial.evalLastZero (_root_.MvPolynomial.rename e p)) =
      aeval (Function.update X i₀ (0 : _root_.MvPolynomial σ ℝ)) p := by
    have h : (_root_.MvPolynomial.rename (R := ℝ) (fun j : Fin m ↦ e.symm j.castSucc)).comp
        ((aeval (Fin.snoc X (0 : _root_.MvPolynomial (Fin m) ℝ))).comp
          (_root_.MvPolynomial.rename e)) =
        aeval (Function.update X i₀ (0 : _root_.MvPolynomial σ ℝ)) := by
      refine _root_.MvPolynomial.algHom_ext fun i ↦ ?_
      simp only [AlgHom.comp_apply, rename_X]
      by_cases hi : i = i₀
      · subst hi; simp [hei₀]
      · have hne : e i ≠ Fin.last m := by
          rw [← hei₀]; exact fun h ↦ hi (e.injective h)
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
        rw [← hj, aeval_X, Fin.snoc_castSucc, rename_X, aeval_X, Function.update_of_ne hi]
        congr 1
        have := congrArg e.symm hj
        simpa using this
    exact AlgHom.congr_fun h p
  rwa [← heq]

/-- Specializing any variable `i₀` of a finite-variable real-stable polynomial to a real number
`c : ℝ` preserves real stability. -/
theorem IsRealStable.evalReal {σ : Type*} [Finite σ] [DecidableEq σ] (i₀ : σ) (c : ℝ)
    {p : _root_.MvPolynomial σ ℝ} (hp : p.IsRealStable) :
    (aeval (Function.update X i₀ (C c : _root_.MvPolynomial σ ℝ)) p).IsRealStable := by
  have hshift := IsRealStable.shiftReal (Function.update (0 : σ → ℝ) i₀ c) hp
  have hzero := IsRealStable.evalZeroAt i₀ hshift
  have heq : aeval (Function.update X i₀ (0 : _root_.MvPolynomial σ ℝ))
      (aeval (fun i : σ ↦ X i + C (Function.update (0 : σ → ℝ) i₀ c i)) p) =
      aeval (Function.update X i₀ (C c : _root_.MvPolynomial σ ℝ)) p := by
    have h : (aeval (Function.update X i₀ (0 : _root_.MvPolynomial σ ℝ))).comp
        (aeval (fun i : σ ↦ X i + C (Function.update (0 : σ → ℝ) i₀ c i))) =
        aeval (Function.update X i₀ (C c : _root_.MvPolynomial σ ℝ)) := by
      refine _root_.MvPolynomial.algHom_ext fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    exact AlgHom.congr_fun h p
  rwa [← heq]

/-- Partial differentiation with respect to any coordinate `i₀` on a finite variable set preserves
real stability. -/
theorem IsRealStable.pderiv {σ : Type*} [Finite σ] (i₀ : σ) {p : _root_.MvPolynomial σ ℝ}
    (hp : p.IsRealStable) : (_root_.MvPolynomial.pderiv i₀ p).IsRealStable := by
  obtain ⟨m, e, hei₀⟩ := exists_equiv_fin_last i₀
  rw [← isRealStable_rename_equiv e, rename_pderiv_equiv, hei₀]
  exact @_root_.MvPolynomial.IsRealStable.pderiv_last m (_root_.MvPolynomial.rename e p)
    (IsRealStable.rename e hp)

/-- Every real-stable polynomial whose diagonal univariate specialization
`aeval (fun _ ↦ Polynomial.X) p` is nonzero splits completely over `ℝ`. -/
theorem IsRealStable.splits_aeval_X {σ : Type*} {p : _root_.MvPolynomial σ ℝ}
    (hp : p.IsRealStable) (hq0 : aeval (fun _ : σ ↦ (_root_.Polynomial.X : ℝ[X])) p ≠ 0) :
    (aeval (fun _ : σ ↦ (_root_.Polynomial.X : ℝ[X])) p).Splits := by
  let q : ℝ[X] := aeval (fun _ : σ ↦ (_root_.Polynomial.X : ℝ[X])) p
  have hp0 : p ≠ 0 := by rintro rfl; exact hq0 (map_zero _)
  have hp_nz := hp.resolve_left hp0
  by_cases hne_σ : Nonempty σ
  · refine PaperLib.Polynomial.splits_real_of_upper_ne_zero hq0 fun z hz ↦ ?_
    have hev : (q.map (algebraMap ℝ ℂ)).eval z = aeval (fun _ : σ ↦ z) p := by
      have h : ((_root_.Polynomial.aeval z).restrictScalars ℝ).comp
          ((_root_.Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)).comp
            (aeval (fun _ : σ ↦ (_root_.Polynomial.X : ℝ[X])))) = aeval (fun _ : σ ↦ z) :=
        _root_.MvPolynomial.algHom_ext fun _ ↦ by simp
      simpa [q] using AlgHom.congr_fun h p
    rw [hev]
    exact hp_nz _ fun _ ↦ hz
  · rw [not_nonempty_iff] at hne_σ
    have hconst : ∀ r : _root_.MvPolynomial σ ℝ,
        aeval (fun _ : σ ↦ (_root_.Polynomial.X : ℝ[X])) r =
          _root_.Polynomial.C (constantCoeff r) := fun r ↦ by
      induction r using _root_.MvPolynomial.induction_on with
      | C a => simp
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | mul_X _ i _ => exact isEmptyElim i
    rw [hconst p]
    exact _root_.Polynomial.Splits.C _

end Closure

end PaperLib.MvPolynomial

namespace PaperLib.Polynomial

/-- A nonzero real univariate polynomial `f` splits over `ℝ` if and only if its embedding into
`MvPolynomial Unit ℝ` is real-stable. -/
theorem splits_iff_isRealStable_aeval_X {f : ℝ[X]} (hf : f ≠ 0) :
    f.Splits ↔
      (_root_.Polynomial.aeval
        (_root_.MvPolynomial.X () : _root_.MvPolynomial Unit ℝ) f).IsRealStable := by
  let p : _root_.MvPolynomial Unit ℝ := _root_.Polynomial.aeval (_root_.MvPolynomial.X ()) f
  have hback : _root_.MvPolynomial.aeval (fun _ : Unit ↦ (_root_.Polynomial.X : ℝ[X])) p = f := by
    have h : (_root_.MvPolynomial.aeval (fun _ : Unit ↦ (_root_.Polynomial.X : ℝ[X]))).comp
        (_root_.Polynomial.aeval (_root_.MvPolynomial.X () : _root_.MvPolynomial Unit ℝ)) =
        AlgHom.id ℝ ℝ[X] :=
      _root_.Polynomial.algHom_ext (by simp)
    exact AlgHom.congr_fun h f
  refine ⟨fun hs ↦ Or.inr fun z hz h0 ↦ ?_, fun hp ↦ ?_⟩
  · have hev : _root_.MvPolynomial.aeval z p = (f.map (algebraMap ℝ ℂ)).eval (z ()) := by
      have h : (_root_.MvPolynomial.aeval z).comp
          (_root_.Polynomial.aeval (_root_.MvPolynomial.X () : _root_.MvPolynomial Unit ℝ)) =
          ((_root_.Polynomial.aeval (z ())).restrictScalars ℝ).comp
            (_root_.Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)) :=
        _root_.Polynomial.algHom_ext (by simp)
      simpa [p] using AlgHom.congr_fun h f
    rw [hev] at h0
    have hfC_ne : f.map (algebraMap ℝ ℂ) ≠ 0 := _root_.Polynomial.map_ne_zero hf
    have hmem : z () ∈ (f.map (algebraMap ℝ ℂ)).roots :=
      (_root_.Polynomial.mem_roots hfC_ne).mpr h0
    have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
    have hsub : f.roots.map (algebraMap ℝ ℂ) = (f.map (algebraMap ℝ ℂ)).roots := by
      refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun w ↦ ?_) ?_
      · by_cases hw : w.im = 0
        · have hweq : (algebraMap ℝ ℂ) w.re = w := Complex.ext rfl (by simpa using hw.symm)
          rw [← hweq, Multiset.count_map_eq_count' _ _ hinj,
            _root_.Polynomial.count_roots, _root_.Polynomial.count_roots]
          exact (_root_.Polynomial.eq_rootMultiplicity_map hinj w.re).le
        · rw [Multiset.count_eq_zero.mpr fun hm ↦ by
            rcases Multiset.mem_map.mp hm with ⟨r, _, rfl⟩; exact hw (by simp)]
          exact Nat.zero_le _
      · rw [Multiset.card_map, _root_.Polynomial.splits_iff_card_roots.mp hs]
        simpa [_root_.Polynomial.natDegree_map_eq_of_injective hinj] using
          _root_.Polynomial.card_roots' (f.map (algebraMap ℝ ℂ))
    rw [← hsub] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨r, _, heq⟩
    have := hz ()
    rw [← heq] at this
    simp at this
  · rw [← hback]
    exact PaperLib.MvPolynomial.IsRealStable.splits_aeval_X hp (by rwa [hback])

end PaperLib.Polynomial

/-! ### 3. Walsh Polarization Step and Multiaffine Lieb–Sokal Differential Contraction -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section WalshAndLiebSokal

/-- Univariate complex polynomial obtained by varying coordinate `i` of `p` while freezing all
other coordinates at `z`. -/
@[expose] noncomputable def evalCoordPoly {τ : Type*} [DecidableEq τ] (i : τ) (z : τ → ℂ)
    (p : _root_.MvPolynomial τ ℝ) : ℂ[X] :=
  aeval (Function.update (fun k ↦ _root_.Polynomial.C (z k)) i _root_.Polynomial.X) p

/-- Evaluating `PaperLib.MvPolynomial.evalCoordPoly i z p` at `w` agrees with
`aeval (Function.update z i w) p`. -/
lemma eval_evalCoordPoly {τ : Type*} [DecidableEq τ] (i : τ) (z : τ → ℂ)
    (p : _root_.MvPolynomial τ ℝ) (w : ℂ) :
    (evalCoordPoly i z p).eval w = aeval (Function.update z i w) p := by
  have h : ((_root_.Polynomial.aeval w).restrictScalars ℝ).comp
      (aeval (Function.update (fun k ↦ _root_.Polynomial.C (z k)) i _root_.Polynomial.X) :
        _root_.MvPolynomial τ ℝ →ₐ[ℝ] ℂ[X]) = aeval (Function.update z i w) :=
    _root_.MvPolynomial.algHom_ext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
  simpa [evalCoordPoly] using AlgHom.congr_fun h p

/-- Evaluating `(PaperLib.MvPolynomial.evalCoordPoly i z p).derivative` gives `aeval` of
`pderiv i p`. -/
lemma eval_derivative_evalCoordPoly {τ : Type*} [DecidableEq τ] (i : τ) (z : τ → ℂ)
    (p : _root_.MvPolynomial τ ℝ) (w : ℂ) :
    (evalCoordPoly i z p).derivative.eval w =
      aeval (Function.update z i w) (_root_.MvPolynomial.pderiv i p) := by
  induction p using _root_.MvPolynomial.induction_on with
  | C a => simp [evalCoordPoly]
  | add p q hp hq =>
    rw [evalCoordPoly, map_add, _root_.Polynomial.derivative_add, _root_.Polynomial.eval_add,
      map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p k hp =>
    have hmul : evalCoordPoly i z (p * X k) =
        evalCoordPoly i z p *
          Function.update (fun j ↦ _root_.Polynomial.C (z j)) i _root_.Polynomial.X k := by
      simp [evalCoordPoly]
    rw [hmul, _root_.Polynomial.derivative_mul, _root_.Polynomial.eval_add,
      _root_.Polynomial.eval_mul, _root_.Polynomial.eval_mul, _root_.MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, hp, eval_evalCoordPoly]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, _root_.MvPolynomial.pderiv_X_of_ne hki]

/-- The univariate degree of `PaperLib.MvPolynomial.evalCoordPoly i z p` is at most
`p.degreeOf i`. -/
lemma degree_evalCoordPoly_le {τ : Type*} [DecidableEq τ] (i : τ) (z : τ → ℂ)
    (p : _root_.MvPolynomial τ ℝ) :
    (evalCoordPoly i z p).degree ≤ (p.degreeOf i : WithBot ℕ) := by
  classical
  conv_lhs => rw [evalCoordPoly, p.as_sum, map_sum]
  refine (_root_.Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hle : s i ≤ p.degreeOf i := _root_.MvPolynomial.monomial_le_degreeOf i hs
  rw [aeval_monomial]
  have hprod : s.prod (fun k e ↦
      Function.update (fun j ↦ _root_.Polynomial.C (z j)) i
        (_root_.Polynomial.X : ℂ[X]) k ^ e) =
      _root_.Polynomial.C (∏ k ∈ s.support.erase i, z k ^ s k) *
        (_root_.Polynomial.X : ℂ[X]) ^ s i := by
    rw [Finsupp.prod]
    by_cases hmem : i ∈ s.support
    · rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
      simp only [Function.update_self]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), map_pow]
    · have hs0 : s i = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [Finset.erase_eq_of_notMem hmem, hs0, pow_zero, mul_one, map_prod]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ i := fun h ↦ hmem (by subst h; exact hk)
      rw [Function.update_of_ne hne, map_pow]
  have halg : (algebraMap ℝ ℂ[X]) (p.coeff s) = _root_.Polynomial.C (p.coeff s : ℂ) := rfl
  rw [halg, hprod, ← mul_assoc, ← map_mul]
  set c_s : ℂ := (p.coeff s : ℂ) * ∏ k ∈ s.support.erase i, z k ^ s k
  by_cases hc0 : c_s = 0
  · simp [hc0]
  · rw [_root_.Polynomial.degree_C_mul hc0, _root_.Polynomial.degree_X_pow]
    exact WithBot.coe_le_coe.mpr hle

/-- **One-step Walsh Polarization**: if `1 ≤ d` and `p : MvPolynomial (σ ⊕ Unit) ℝ` is real-stable
of degree at most `d` in `Sum.inr ()`, then introducing a fresh variable `Sum.inr 1` via
`p(z, w) + ((w' - w) / d) * ∂_w p(z, w)` produces a real-stable polynomial in
`MvPolynomial (σ ⊕ Fin 2) ℝ`. -/
theorem IsRealStable.walshPolarizeStep {σ : Type*} {d : ℕ} (hd : 1 ≤ d)
    {p : _root_.MvPolynomial (σ ⊕ Unit) ℝ} (hp : p.IsRealStable)
    (hdeg : p.degreeOf (Sum.inr ()) ≤ d) :
    (_root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2))) p +
      C (1 / (d : ℝ)) * (X (Sum.inr 1) - X (Sum.inr 0)) *
        _root_.MvPolynomial.rename (Sum.map id (fun _ : Unit ↦ (0 : Fin 2)))
          (_root_.MvPolynomial.pderiv (Sum.inr ()) p)).IsRealStable := by
  classical
  let emb : σ ⊕ Unit → σ ⊕ Fin 2 := Sum.map id (fun _ ↦ 0)
  by_cases hp0 : p = 0
  · subst hp0; simp
  · right
    have hp_nz := hp.resolve_left hp0
    intro z hz
    let z₀ : σ ⊕ Unit → ℂ := Sum.elim (fun i ↦ z (Sum.inl i)) (fun _ ↦ z (Sum.inr 0))
    let w : ℂ := z (Sum.inr 0)
    let w' : ℂ := z (Sum.inr 1)
    let g : ℂ[X] := evalCoordPoly (Sum.inr ()) z₀ p
    have hg_upper : ∀ u : ℂ, 0 < u.im → g.eval u ≠ 0 := fun u hu ↦ by
      rw [eval_evalCoordPoly]
      exact hp_nz _ fun k ↦ by
        cases k with
        | inl i => simpa [z₀] using hz (Sum.inl i)
        | inr u₀ => cases u₀; simpa using hu
    have hg0 : g ≠ 0 := fun h0 ↦ hg_upper Complex.I (by simp) (by simp [h0])
    have hg_deg : g.degree ≤ (d : WithBot ℕ) :=
      (degree_evalCoordPoly_le (Sum.inr ()) z₀ p).trans (WithBot.coe_le_coe.mpr hdeg)
    have hcomp : z ∘ emb = Function.update z₀ (Sum.inr ()) w := by
      ext k; cases k with | inl i => simp [emb, z₀] | inr u => cases u; simp [emb, z₀, w]
    have hev1 : aeval z (_root_.MvPolynomial.rename emb p) = g.eval w := by
      rw [aeval_rename, hcomp, ← eval_evalCoordPoly]
    have hev2 :
        aeval z (_root_.MvPolynomial.rename emb (_root_.MvPolynomial.pderiv (Sum.inr ()) p)) =
          g.derivative.eval w := by
      rw [aeval_rename, hcomp, ← eval_derivative_evalCoordPoly]
    have hev : aeval z (_root_.MvPolynomial.rename emb p +
        C (1 / (d : ℝ)) * (X (Sum.inr 1) - X (Sum.inr 0)) *
          _root_.MvPolynomial.rename emb (_root_.MvPolynomial.pderiv (Sum.inr ()) p)) =
        g.eval w + (w' - w) / (d : ℂ) * g.derivative.eval w := by
      rw [map_add, map_mul, map_mul, hev1, hev2]
      simp only [aeval_C, map_sub, aeval_X, Complex.coe_algebraMap, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast, w, w']
      ring
    rw [hev]
    exact PaperLib.Polynomial.eval_add_sub_div_mul_derivative_ne_zero hd hg0 hg_deg hg_upper
      (hz (Sum.inr 0)) (hz (Sum.inr 1))

private lemma eq_add_X_mul_pderiv_of_degreeOf_le_one {τ : Type*} [DecidableEq τ] (i : τ)
    {p : _root_.MvPolynomial τ ℝ} (hdeg : p.degreeOf i ≤ 1) :
    p = aeval (Function.update X i 0) p + X i * _root_.MvPolynomial.pderiv i p ∧
      _root_.MvPolynomial.pderiv i p =
        aeval (Function.update X i 0) (_root_.MvPolynomial.pderiv i p) := by
  classical
  have hmon : ∀ s : τ →₀ ℕ, s i ≤ 1 → ∀ a : ℝ,
      monomial s a = aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ)) (monomial s a) +
        X i * _root_.MvPolynomial.pderiv i (monomial s a) ∧
      _root_.MvPolynomial.pderiv i (monomial s a) =
        aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ))
          (_root_.MvPolynomial.pderiv i (monomial s a)) := by
    intro s hsi a
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsi with hs0 | hs1
    · have hnot : i ∉ s.support := Finsupp.notMem_support_iff.mpr hs0
      have haev : aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ)) (monomial s a) =
          monomial s a := by
        rw [aeval_monomial, monomial_eq, algebraMap_eq]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        dsimp only
        rw [Function.update_of_ne (fun (h : k = i) ↦ hnot (h ▸ hk))]
      have hpd0 : _root_.MvPolynomial.pderiv i (monomial s a) = 0 := by
        rw [_root_.MvPolynomial.pderiv_monomial, hs0]; simp
      rw [haev, hpd0, mul_zero, add_zero, map_zero]
      exact ⟨rfl, rfl⟩
    · have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
      have haev0 :
          aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ)) (monomial s a) = 0 := by
        rw [aeval_monomial, Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
        simp [hs1]
      let s' : τ →₀ ℕ := s - Finsupp.single i 1
      have hpd1 : _root_.MvPolynomial.pderiv i (monomial s a) = monomial s' a := by
        rw [_root_.MvPolynomial.pderiv_monomial, hs1]; simp [s']
      have hsub0 : s' i = 0 := by simp [s', hs1]
      have hnot_sub : i ∉ s'.support := Finsupp.notMem_support_iff.mpr hsub0
      have haev_sub : aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ))
          (monomial s' a) = monomial s' a := by
        rw [aeval_monomial, monomial_eq, algebraMap_eq]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        dsimp only
        rw [Function.update_of_ne (fun (h : k = i) ↦ hnot_sub (h ▸ hk))]
      have hXmul : (X i : _root_.MvPolynomial τ ℝ) * monomial s' a = monomial s a := by
        rw [X, monomial_mul_monomial, one_mul]
        congr 2; ext k
        by_cases hki : k = i
        · subst hki; simp [s', hs1]
        · simp [s', Finsupp.single_eq_of_ne hki]
      rw [haev0, zero_add, hpd1, hXmul, haev_sub]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs ↦
      (hmon s ((_root_.MvPolynomial.monomial_le_degreeOf i hs).trans hdeg) (p.coeff s)).1
  · conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun s hs ↦
      (hmon s ((_root_.MvPolynomial.monomial_le_degreeOf i hs).trans hdeg) (p.coeff s)).2

private lemma aeval_update_evalZero {τ : Type*} [DecidableEq τ] (i : τ) (z : τ → ℂ) (w : ℂ)
    (p : _root_.MvPolynomial τ ℝ) :
    aeval (Function.update z i w)
        (aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ)) p) =
      aeval z (aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ)) p) := by
  have h : (aeval (Function.update z i w)).comp
      (aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ))) =
      (aeval z).comp (aeval (Function.update X i (0 : _root_.MvPolynomial τ ℝ))) :=
    _root_.MvPolynomial.algHom_ext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
  exact AlgHom.congr_fun h p

/-- **Multiaffine Lieb–Sokal Differential Contraction**: if `p : MvPolynomial (σ ⊕ Fin 2) ℝ` is
real-stable on a finite variable set and has degree at most `1` in `w = Sum.inr 1`, then
`(1 - ∂_w ∂_y) p = p - pderiv (Sum.inr 1) (pderiv (Sum.inr 0) p)` is real-stable. -/
theorem IsRealStable.sub_pderiv_pderiv_of_degreeOf_le_one {σ : Type*} [Finite σ]
    {p : _root_.MvPolynomial (σ ⊕ Fin 2) ℝ} (hp : p.IsRealStable)
    (hdeg : p.degreeOf (Sum.inr 1) ≤ 1) :
    (p - _root_.MvPolynomial.pderiv (Sum.inr 1)
      (_root_.MvPolynomial.pderiv (Sum.inr 0) p)).IsRealStable := by
  classical
  cases nonempty_fintype σ
  let iy : σ ⊕ Fin 2 := Sum.inr 0
  let iw : σ ⊕ Fin 2 := Sum.inr 1
  obtain ⟨hp_decomp, hB_fixed⟩ := eq_add_X_mul_pderiv_of_degreeOf_le_one iw hdeg
  let A := aeval (Function.update X iw (0 : _root_.MvPolynomial (σ ⊕ Fin 2) ℝ)) p
  let B := _root_.MvPolynomial.pderiv iw p
  have hcomm_pd : _root_.MvPolynomial.pderiv iw (_root_.MvPolynomial.pderiv iy p) =
      _root_.MvPolynomial.pderiv iy B :=
    _root_.MvPolynomial.pderiv_comm iw iy p
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hB0 : B = 0
    · have hq_eq : p - _root_.MvPolynomial.pderiv iw (_root_.MvPolynomial.pderiv iy p) = p := by
        rw [hcomm_pd, hB0, map_zero, sub_zero]
      rwa [hq_eq]
    · right
      have hp_nz := hp.resolve_left hp0
      have hB_nz := (IsRealStable.pderiv iw hp).resolve_left hB0
      intro z hz
      have hA_indep : ∀ w : ℂ, aeval (Function.update z iw w) A = aeval z A :=
        fun w ↦ aeval_update_evalZero iw z w p
      have hB_indep : ∀ w : ℂ, aeval (Function.update z iw w) B = aeval z B := fun w ↦ by
        change aeval (Function.update z iw w) (_root_.MvPolynomial.pderiv iw p) =
          aeval z (_root_.MvPolynomial.pderiv iw p)
        rw [hB_fixed]
        exact aeval_update_evalZero iw z w (_root_.MvPolynomial.pderiv iw p)
      let Aval : ℂ := aeval z A
      let Bval : ℂ := aeval z B
      have hBval_ne : Bval ≠ 0 := hB_nz z hz
      have hAB_im : 0 ≤ (Aval / Bval).im := by
        by_contra hneg
        push Not at hneg
        let w_bad : ℂ := -(Aval / Bval)
        have hw_im : 0 < w_bad.im := by simp [w_bad]; linarith
        have hz_bad : ∀ k : σ ⊕ Fin 2, 0 < (Function.update z iw w_bad k).im := fun k ↦ by
          by_cases hk : k = iw
          · subst hk; simpa using hw_im
          · simpa [hk] using hz k
        have hev_p : aeval (Function.update z iw w_bad) p = Aval + w_bad * Bval := by
          conv_lhs => rw [hp_decomp]
          rw [map_add, map_mul, aeval_X, Function.update_self]
          exact congrArg₂ (· + ·) (hA_indep w_bad) (congrArg (w_bad * ·) (hB_indep w_bad))
        have hvan : Aval + w_bad * Bval = 0 := by
          dsimp [w_bad]; rw [neg_mul, div_mul_cancel₀ Aval hBval_ne, add_neg_cancel]
        exact hp_nz _ hz_bad (hev_p.trans hvan)
      let bPoly : ℂ[X] := evalCoordPoly iy z B
      have hb_eval_y0 : bPoly.eval (z iy) = Bval := by
        rw [eval_evalCoordPoly, Function.update_eq_self]
      have hb_ne : bPoly ≠ 0 := fun h0 ↦ hBval_ne (by rw [← hb_eval_y0, h0]; simp)
      have hb_upper : ∀ y : ℂ, 0 < y.im → bPoly.eval y ≠ 0 := fun y hy ↦ by
        rw [eval_evalCoordPoly]
        exact hB_nz _ fun k ↦ by
          by_cases hk : k = iy
          · subst hk; simpa using hy
          · simpa [hk] using hz k
      have hb_deriv : bPoly.derivative.eval (z iy) =
          aeval z (_root_.MvPolynomial.pderiv iy B) := by
        rw [eval_derivative_evalCoordPoly, Function.update_eq_self]
      let Dval : ℂ := aeval z (_root_.MvPolynomial.pderiv iy B)
      have hlog_im : (Dval / Bval).im ≤ 0 := by
        change (aeval z (_root_.MvPolynomial.pderiv iy B) / Bval).im ≤ 0
        rw [← hb_deriv, ← hb_eval_y0,
          (IsAlgClosed.splits bPoly).eval_derivative_div_eval_of_ne_zero
            (by rwa [hb_eval_y0])]
        refine PaperLib.Polynomial.multiset_im_sum_nonpos _ ?_
        intro u hu
        rcases Multiset.mem_map.mp hu with ⟨ζ, hζ, rfl⟩
        have hζ_im : ζ.im ≤ 0 := by
          by_contra hpos
          exact hb_upper ζ (not_le.mp hpos) ((_root_.Polynomial.mem_roots hb_ne).mp hζ)
        have hdiff_im : 0 < (z iy - ζ).im := by simp only [Complex.sub_im]; linarith [hz iy]
        rw [one_div, Complex.inv_im]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdiff_im.le)
          (Complex.normSq_nonneg _)
      have hev_tot : aeval z (p - _root_.MvPolynomial.pderiv iw (_root_.MvPolynomial.pderiv iy p)) =
          Aval - Dval + z iw * Bval := by
        rw [hcomm_pd, map_sub]
        have hev_p0 : aeval z p = Aval + z iw * Bval := by
          conv_lhs => rw [hp_decomp]
          rw [map_add, map_mul, aeval_X]
        rw [hev_p0]; dsimp [Dval]; ring
      intro hzero
      rw [hev_tot] at hzero
      have hdiv0 : (Aval - Dval + z iw * Bval) / Bval = 0 := by rw [hzero, zero_div]
      rw [add_div, sub_div, mul_div_cancel_right₀ _ hBval_ne] at hdiv0
      have him0 := congrArg Complex.im hdiv0
      simp only [Complex.add_im, Complex.sub_im, Complex.zero_im] at him0
      linarith [hz iw]

/-- Specializing `w = 0` after `1 - ∂_w ∂_y` shows that `A - ∂_y B` is real-stable whenever
`A + w B` is real-stable. -/
theorem IsRealStable.liebSokalStep {σ : Type*} [Finite σ] [DecidableEq σ]
    {p : _root_.MvPolynomial (σ ⊕ Fin 2) ℝ} (hp : p.IsRealStable)
    (hdeg : p.degreeOf (Sum.inr 1) ≤ 1) :
    (aeval (Function.update X (Sum.inr 1) (0 : _root_.MvPolynomial (σ ⊕ Fin 2) ℝ))
      (p - _root_.MvPolynomial.pderiv (Sum.inr 1)
        (_root_.MvPolynomial.pderiv (Sum.inr 0) p))).IsRealStable :=
  IsRealStable.evalZeroAt (Sum.inr 1) (IsRealStable.sub_pderiv_pderiv_of_degreeOf_le_one hp hdeg)

end WalshAndLiebSokal

end PaperLib.MvPolynomial
