module

public import PaperLib.Algebra.HyperbolicPolynomial.Stability

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Boundary Specialization, Partial Differentiation, and Coefficient Positivity

This module develops boundary coordinate specialization (`MvPolynomial.specializeZeroAt`) and
boundary partial differentiation (`MvPolynomial.pderivZeroAt`), proves strict degree-`n`
coefficient positivity for strongly H-stable homogeneous polynomials and coefficient nonnegativity
for H-stable homogeneous polynomials (up to positive-orthant normalization), establishes limit
closure under coefficientwise convergence, and proves H-stability and strong H-stability closure
under `MvPolynomial.pderivZeroAt`.

## Main declarations

- `MvPolynomial.specializeZeroAt`, `MvPolynomial.pderivZeroAt`,
  `MvPolynomial.coeff_specializeZeroAt`, `MvPolynomial.coeff_pderivZeroAt`: boundary coordinate
  specialization $x_k = 0$ and boundary derivative $p'_k|_{x_k = 0}$.
- `MvPolynomial.IsHomogeneous.coeff_div_eval_pos_of_isStronglyHStable`,
  `MvPolynomial.IsHomogeneous.coeff_div_eval_nonneg_of_isHStable`: strict coefficient positivity for
  strongly H-stable polynomials and coefficient nonnegativity for H-stable polynomials.
- `MvPolynomial.IsHomogeneous.eq_zero_or_isHStable_of_tendsto_coeff`: coefficientwise limit closure.
- `MvPolynomial.IsHomogeneous.pderivZeroAt_eq_zero_or_isHStable`,
  `MvPolynomial.IsHomogeneous.pderivZeroAt_isStronglyHStable`: boundary derivative closure for
  H-stable and strongly H-stable homogeneous polynomials.
-/

public section

noncomputable section

open Filter Finset Topology

universe u

namespace MvPolynomial

/-! ### Boundary coordinate specialization (`specializeZeroAt`) and `pderivZeroAt` -/

/-- Specialize coordinate `k : ι` to `0`, landing in `MvPolynomial {i : ι // i ≠ k} R`. -/
def specializeZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) : MvPolynomial {i : ι // i ≠ k} R :=
  aeval (fun i ↦ if hi : i = k then 0 else X ⟨i, hi⟩) p

/-- Unfolding identity for `MvPolynomial.specializeZeroAt`. -/
theorem specializeZeroAt_def {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) :
    specializeZeroAt k p = aeval (fun i ↦ if hi : i = k then 0 else X ⟨i, hi⟩) p := by rfl

/-- Evaluating `specializeZeroAt k p` at `y` evaluates `p` with `0` at `k` and `y` elsewhere. -/
@[simp]
theorem eval_specializeZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) (y : {i : ι // i ≠ k} → R) :
    eval y (specializeZeroAt k p) = eval (fun i ↦ if hi : i = k then 0 else y ⟨i, hi⟩) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [specializeZeroAt_def]
  | add f g ihf ihg =>
    rw [specializeZeroAt_def, map_add, map_add, map_add, ← specializeZeroAt_def,
      ← specializeZeroAt_def, ihf, ihg]
  | mul_X f i ihf =>
    rw [specializeZeroAt_def, map_mul, aeval_X, map_mul, map_mul, eval_X, ← specializeZeroAt_def,
      ihf]
    congr 1
    by_cases hi : i = k <;> simp [hi]

/-- `specializeZeroAt` commutes with ring homomorphisms on coefficients. -/
theorem map_specializeZeroAt {ι R S : Type*} [CommSemiring R] [CommSemiring S] [DecidableEq ι]
    (φ : R →+* S) (k : ι) (p : MvPolynomial ι R) :
    (specializeZeroAt k p).map φ = specializeZeroAt k (p.map φ) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [specializeZeroAt_def]
  | add f g ihf ihg =>
    rw [specializeZeroAt_def, map_add, map_add, map_add, specializeZeroAt_def, map_add,
      ← specializeZeroAt_def, ← specializeZeroAt_def, ← specializeZeroAt_def,
      ← specializeZeroAt_def, ihf, ihg]
  | mul_X f i ihf =>
    rw [specializeZeroAt_def, map_mul, aeval_X, map_mul, map_mul, map_X, specializeZeroAt_def,
      map_mul, aeval_X, ← specializeZeroAt_def, ← specializeZeroAt_def, ihf]
    congr 1
    by_cases hi : i = k <;> simp [hi]

/-- Coefficient formula for `specializeZeroAt k p`. -/
theorem coeff_specializeZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) (s' : {i : ι // i ≠ k} →₀ ℕ) :
    (specializeZeroAt k p).coeff s' = p.coeff (s'.mapDomain Subtype.val) := by
  classical
  rw [specializeZeroAt_def]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ t : ι →₀ ℕ,
      (aeval (fun i ↦ if hi : i = k then (0 : MvPolynomial {i : ι // i ≠ k} R) else X ⟨i, hi⟩)
        (monomial t (p.coeff t))).coeff s' =
        if t = s'.mapDomain Subtype.val then p.coeff t else 0 := by
    intro t
    rw [aeval_monomial, algebraMap_eq]
    by_cases htk : t k = 0
    · have hprod_eq : (t.prod fun i e ↦
          (if hi : i = k then (0 : MvPolynomial {i : ι // i ≠ k} R) else X ⟨i, hi⟩) ^ e) =
          monomial (t.comapDomain Subtype.val Subtype.val_injective.injOn) 1 := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod, Finsupp.prod]
        refine prod_bij' (fun i hi ↦ ⟨i, fun hik ↦ Finsupp.mem_support_iff.mp hi (hik ▸ htk)⟩)
          (fun u _ ↦ u.1)
          (fun i hi ↦ by simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hi)
          (fun u hu ↦ by simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hu)
          (fun _ _ ↦ rfl) (fun _ _ ↦ Subtype.ext rfl) (fun i hi ↦ ?_)
        have hik : i ≠ k := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ htk)
        simp [hik]
      rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial]
      have heq_iff : t.comapDomain Subtype.val Subtype.val_injective.injOn = s' ↔
          t = s'.mapDomain Subtype.val := by
        constructor
        · rintro rfl
          apply Finsupp.ext; intro i
          rcases eq_or_ne i k with rfl | hi
          · rw [htk, eq_comm, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨u, hu⟩; exact u.2 hu
          · let u : {j : ι // j ≠ k} := ⟨i, hi⟩
            change t i = (Finsupp.mapDomain Subtype.val _) u.1
            rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; rfl
        · rintro rfl
          apply Finsupp.ext; intro u
          change (Finsupp.mapDomain Subtype.val s') u.1 = s' u
          exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective s' u
      simp [heq_iff]
    · have hk_mem : k ∈ t.support := Finsupp.mem_support_iff.mpr htk
      rw [Finsupp.prod, ← insert_erase hk_mem, prod_insert (notMem_erase _ _)]
      simp only [↓reduceDIte, zero_pow htk, zero_mul, mul_zero,
        show (0 : MvPolynomial {i : ι // i ≠ k} R).coeff s' = 0 from rfl]
      by_cases heq : t = s'.mapDomain Subtype.val
      · exfalso; apply htk
        rw [heq, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨u, hu⟩; exact u.2 hu
      · simp [heq]
  simp_rw [hterm]
  by_cases hmem : s'.mapDomain Subtype.val ∈ p.support
  · rw [sum_eq_single (s'.mapDomain Subtype.val)]
    · simp
    · intro t _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [sum_eq_zero, notMem_support_iff.mp hmem]
    intro t ht
    split_ifs with heq
    · subst heq; exact absurd ht hmem
    · rfl

/-- `specializeZeroAt` preserves homogeneity of degree `n`. -/
theorem IsHomogeneous.specializeZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι]
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ι) :
    (MvPolynomial.specializeZeroAt k p).IsHomogeneous n := by
  intro s' hs'
  rw [coeff_specializeZeroAt] at hs'
  have hdeg := hp hs'
  have hw : Finsupp.weight (1 : ι → ℕ) (s'.mapDomain Subtype.val) =
      Finsupp.weight (1 : {i : ι // i ≠ k} → ℕ) s' := by
    simp [Finsupp.weight]
  rwa [hw] at hdeg

/-- Differentiate `p` with respect to `x_k` and then specialize `x_k = 0`. -/
def pderivZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) : MvPolynomial {i : ι // i ≠ k} R :=
  specializeZeroAt k (pderiv k p)

/-- Unfolding identity for `MvPolynomial.pderivZeroAt`. -/
theorem pderivZeroAt_def {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) :
    pderivZeroAt k p = specializeZeroAt k (pderiv k p) := by rfl

/-- The `s'`-coefficient of `pderivZeroAt k p` equals the `(s' + e_k)`-coefficient of `p`. -/
theorem coeff_pderivZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι] (k : ι)
    (p : MvPolynomial ι R) (s' : {i : ι // i ≠ k} →₀ ℕ) :
    (pderivZeroAt k p).coeff s' =
      p.coeff (s'.mapDomain Subtype.val + Finsupp.single k 1) := by
  rw [pderivZeroAt_def, coeff_specializeZeroAt, coeff_pderiv]
  have h0 : (s'.mapDomain Subtype.val) k = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨u, hu⟩; exact u.2 hu
  simp [h0]

/-- Boundary partial differentiation `pderivZeroAt k` lowers homogeneous degree from `n + 1`
to `n`. -/
theorem IsHomogeneous.pderivZeroAt {ι R : Type*} [CommSemiring R] [DecidableEq ι]
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous (n + 1)) (k : ι) :
    (MvPolynomial.pderivZeroAt k p).IsHomogeneous n :=
  (hp.pderiv (i := k)).specializeZeroAt k

/-! ### Coefficient positivity, coefficient nonnegativity, and limit closure -/

private lemma coeff_iterate_pderiv_of_eq_zero {ι : Type*} (k : ι) :
    ∀ (r : ℕ) (p : MvPolynomial ι ℝ) (s₀ : ι →₀ ℕ), s₀ k = 0 →
      (((pderiv k)^[r] p).coeff s₀) = (r.factorial : ℝ) * p.coeff (s₀ + Finsupp.single k r)
  | 0, p, s₀, _ => by classical simp
  | r + 1, p, s₀, hs₀ => by
      classical
      rw [Function.iterate_succ_apply, coeff_iterate_pderiv_of_eq_zero k r (pderiv k p) s₀ hs₀,
        coeff_pderiv]
      have hval : (((s₀ + Finsupp.single k r) k : ℝ) + 1) = (r : ℝ) + 1 := by simp [hs₀]
      have hadd : s₀ + Finsupp.single k r + Finsupp.single k 1 =
          s₀ + Finsupp.single k (r + 1) := by
        rw [add_assoc, ← Finsupp.single_add]
      rw [hval, hadd, Nat.factorial_succ]
      push_cast; ring

private lemma iterate_derivative_coordSlice_eval_zero {ι : Type*} [DecidableEq ι] (k : ι) :
    ∀ (r : ℕ) (f : MvPolynomial ι ℂ) (z : ι → ℂ),
      (Polynomial.derivative^[r] (coordSlice k z f)).eval 0 =
        eval (Function.update z k 0) ((pderiv k)^[r] f)
  | 0, f, z => by simp
  | r + 1, f, z => by
      rw [Function.iterate_succ_apply, derivative_coordSlice,
        iterate_derivative_coordSlice_eval_zero k r (pderiv k f) z, Function.iterate_succ_apply]

private lemma iterate_derivative_eval_zero_eq_factorial_mul_coeff :
    ∀ (r : ℕ) (P : Polynomial ℂ),
      (Polynomial.derivative^[r] P).eval 0 = (r.factorial : ℂ) * P.coeff r
  | 0, P => by simp [← Polynomial.coeff_zero_eq_eval_zero]
  | r + 1, P => by
      rw [Function.iterate_succ_apply, iterate_derivative_eval_zero_eq_factorial_mul_coeff r,
        Polynomial.coeff_derivative, Nat.factorial_succ]
      push_cast; ring

private lemma eval_map_ofReal {ι : Type*} (g : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval (fun i ↦ (x i : ℂ)) (g.map (algebraMap ℝ ℂ)) = (eval x g : ℂ) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X f₁ i ih₁ => simp [ih₁]

private lemma map_iterate_pderiv_real {ι : Type*} (k : ι) (r : ℕ)
    (g : MvPolynomial ι ℝ) :
    ((pderiv k)^[r] g).map (algebraMap ℝ ℂ) = (pderiv k)^[r] (g.map (algebraMap ℝ ℂ)) := by
  classical
  induction r with
  | zero => rfl
  | succ l ihl =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihl]
    ext u
    simp only [coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]

private lemma mvpoly_real_eq_zero_of_eval_pos_orthant {ι : Type u} [Finite ι]
    {f : MvPolynomial ι ℝ} (hf : ∀ x : ι → ℝ, (∀ i, 0 < x i) → eval x f = 0) :
    f = 0 := by
  classical
  cases nonempty_fintype ι
  suffices ∀ m : ℕ, ∀ {κ : Type u} [Fintype κ], Fintype.card κ = m →
      ∀ g : MvPolynomial κ ℝ, (∀ x : κ → ℝ, (∀ i, 0 < x i) → eval x g = 0) → g = 0 from
    this (Fintype.card ι) rfl f hf
  intro m
  induction m with
  | zero =>
    intro κ _ hcard g hg
    have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    have hg_eq : g = C (g.coeff 0) := by
      ext s; have hs0 : s = 0 := Finsupp.ext fun i ↦ hemp.elim i; subst hs0; simp
    have h0 := hg (fun i ↦ hemp.elim i) (fun i ↦ hemp.elim i)
    rw [hg_eq, eval_C] at h0; rw [hg_eq, h0, C_0]
  | succ m ih =>
    intro κ _ hcard g hg
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    let i₀ : κ := Classical.arbitrary κ
    have hcard_sub : Fintype.card {i : κ // i ≠ i₀} = m := by
      have := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
      rw [Fintype.card_option] at this; omega
    ext s; change _ = (0 : ℝ)
    set r : ℕ := s i₀
    set s' : {i : κ // i ≠ i₀} →₀ ℕ := s.comapDomain Subtype.val Subtype.val_injective.injOn
    have hs_decomp : s'.mapDomain Subtype.val + Finsupp.single i₀ r = s := by
      apply Finsupp.ext; intro j
      rcases eq_or_ne j i₀ with rfl | hj
      · have h0 : (s'.mapDomain Subtype.val) i₀ = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
        simp [h0, r]
      · let u : {i : κ // i ≠ i₀} := ⟨j, hj⟩
        change (Finsupp.mapDomain Subtype.val s') u.1 + (Finsupp.single i₀ r) j = s j
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
          Finsupp.single_eq_of_ne hj, add_zero]
        rfl
    have hcoeff_gr : (specializeZeroAt i₀ ((pderiv i₀)^[r] g)).coeff s' =
        (r.factorial : ℝ) * g.coeff s := by
      rw [coeff_specializeZeroAt, coeff_iterate_pderiv_of_eq_zero i₀ r g, hs_decomp]
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
    have hgr0 : specializeZeroAt i₀ ((pderiv i₀)^[r] g) = 0 := by
      apply ih hcard_sub
      intro y hy
      set z_ext : κ → ℂ := fun i ↦ if hi : i = i₀ then 0 else (y ⟨i, hi⟩ : ℂ)
      set P : Polynomial ℂ := coordSlice i₀ z_ext (g.map (algebraMap ℝ ℂ))
      have hP0 : P = 0 := by
        by_contra hPne
        have hfin : (Set.Ioi (0 : ℝ)).Finite := by
          refine (P.roots.toFinset.preimage Complex.ofReal
            Complex.ofReal_injective.injOn).finite_toSet.subset fun t ht ↦ ?_
          simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
            Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
          dsimp [P]; rw [eval_coordSlice]
          have hreal : Function.update z_ext i₀ (t : ℂ) =
              fun i ↦ ((if hi : i = i₀ then t else y ⟨i, hi⟩ : ℝ) : ℂ) := by
            ext i; by_cases hi : i = i₀ <;> simp [z_ext, hi]
          rw [hreal, eval_map_ofReal, hg _ (fun i ↦ by
            by_cases hi : i = i₀
            · simp only [hi, ↓reduceDIte]; exact ht
            · simp only [hi, ↓reduceDIte]; exact hy _), Complex.ofReal_zero]
        exact Set.Ioi_infinite 0 hfin
      have h0_ev := iterate_derivative_coordSlice_eval_zero i₀ r (g.map (algebraMap ℝ ℂ)) z_ext
      change (Polynomial.derivative^[r] P).eval 0 = _ at h0_ev
      rw [hP0, Polynomial.iterate_derivative_zero, Polynomial.eval_zero] at h0_ev
      have hupd : Function.update z_ext i₀ 0 = z_ext := by
        ext i; by_cases hi : i = i₀ <;> simp [z_ext, hi]
      have hz_real : z_ext = fun i ↦ ((if hi : i = i₀ then (0 : ℝ) else y ⟨i, hi⟩ : ℝ) : ℂ) := by
        ext i; by_cases hi : i = i₀ <;> simp [z_ext, hi]
      rw [hupd, ← map_iterate_pderiv_real i₀ r g, hz_real, eval_map_ofReal] at h0_ev
      have := Complex.ofReal_eq_zero.mp h0_ev.symm
      rwa [← eval_specializeZeroAt] at this
    rw [hgr0, show (0 : MvPolynomial {i : κ // i ≠ i₀} ℝ).coeff s' = 0 from rfl] at hcoeff_gr
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    exact (mul_eq_zero.mp hcoeff_gr.symm).resolve_left hfac_ne

private lemma exists_real_homog_of_isHStable {ι : Type*} [Finite ι] {p : MvPolynomial ι ℂ}
    {n : ℕ} (hp_hom : p.IsHomogeneous n) (hp : p.IsHStable) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ q : MvPolynomial ι ℝ, q.IsHomogeneous n ∧
      C (eval (fun i ↦ (x i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ) ∧
      ∀ y : ι → ℝ, (∀ i, 0 < y i) → 0 < eval y q := by
  classical
  obtain ⟨hne_pos, hroots_pos⟩ := (hp_hom.isHStable_iff_pos_roots_dirDiffPoly).mp hp
  have hx_ne : eval (fun i ↦ (x i : ℂ)) p ≠ 0 := hne_pos x hx
  set pN : MvPolynomial ι ℂ := C (eval (fun i ↦ (x i : ℂ)) p)⁻¹ * p
  have hpN_hom : pN.IsHomogeneous n := by
    simpa using (isHomogeneous_C ι (eval (fun i ↦ (x i : ℂ)) p)⁻¹).mul hp_hom
  have hpN_pos : ∀ y : ι → ℝ, (∀ i, 0 < y i) →
      (eval (fun i ↦ (y i : ℂ)) pN).im = 0 ∧ 0 < (eval (fun i ↦ (y i : ℂ)) pN).re := by
    intro y hy
    set P := dirDiffPoly p x y
    have hP_deg : P.natDegree = n :=
      le_antisymm (hp_hom.natDegree_dirDiffPoly_le x y)
        (Polynomial.le_natDegree_of_ne_zero ((hp_hom.coeff_dirDiffPoly_top x y).symm ▸ hx_ne))
    have hP_lc : P.leadingCoeff = eval (fun i ↦ (x i : ℂ)) p := by
      rw [Polynomial.leadingCoeff, hP_deg, hp_hom.coeff_dirDiffPoly_top]
    have hcard : P.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hP_deg]
    have hev0 : P.eval 0 = (-1 : ℂ) ^ n * eval (fun i ↦ (y i : ℂ)) p := by
      rw [eval_dirDiffPoly]
      have hy_eq : (fun i ↦ (x i : ℂ) * 0 - (y i : ℂ)) = (-1 : ℂ) • fun i ↦ (y i : ℂ) := by
        ext i; simp
      rw [hy_eq, eval_smul_of_isHomogeneous hp_hom]
    have hprod0 : P.eval 0 = eval (fun i ↦ (x i : ℂ)) p *
        (-1 : ℂ) ^ n * ((P.roots.map Complex.re).prod : ℝ) := by
      conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hP_lc, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      have hmset_eq : P.roots.map (Polynomial.eval 0 ∘ fun x ↦ Polynomial.X - Polynomial.C x) =
          P.roots.map fun r : ℂ ↦ (-1 : ℂ) * (r.re : ℂ) := by
        refine Multiset.map_congr rfl fun r hr ↦ ?_
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        apply Complex.ext <;> simp [(hroots_pos x y hx hy r hr).1]
      have hmc : P.roots.map (fun _ : ℂ ↦ (-1 : ℂ)) = Multiset.replicate n (-1 : ℂ) := by
        rw [← hcard]; simp
      rw [hmset_eq, Multiset.prod_map_mul, hmc, Multiset.prod_replicate, mul_assoc]
      congr 2
      change (Multiset.map (Complex.ofReal ∘ Complex.re) P.roots).prod = _
      rw [← Multiset.map_map Complex.ofReal Complex.re]
      exact (Complex.ofRealHom.map_multiset_prod _).symm
    have hev_pN : eval (fun i ↦ (y i : ℂ)) pN = ((P.roots.map Complex.re).prod : ℝ) := by
      dsimp [pN]; rw [map_mul, eval_C]
      have h1ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have heq_y : eval (fun i ↦ (y i : ℂ)) p =
          eval (fun i ↦ (x i : ℂ)) p * ((P.roots.map Complex.re).prod : ℝ) := by
        apply mul_left_cancel₀ h1ne
        calc (-1 : ℂ) ^ n * eval (fun i ↦ (y i : ℂ)) p = P.eval 0 := hev0.symm
          _ = (-1 : ℂ) ^ n * (eval (fun i ↦ (x i : ℂ)) p *
                ((P.roots.map Complex.re).prod : ℝ)) := by rw [hprod0]; ring
      rw [heq_y, inv_mul_cancel_left₀ hx_ne]
    rw [hev_pN]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_re]
    exact Multiset.prod_pos fun v hv ↦ by
      rcases Multiset.mem_map.mp hv with ⟨r, hr, rfl⟩
      exact (hroots_pos x y hx hy r hr).2
  set q : MvPolynomial ι ℝ := ∑ s ∈ pN.support, monomial s (pN.coeff s).re
  set q_im : MvPolynomial ι ℝ := ∑ s ∈ pN.support, monomial s (pN.coeff s).im
  have hq_im_ev : ∀ y : ι → ℝ, eval y q_im = (eval (fun i ↦ (y i : ℂ)) pN).im := fun y ↦ by
    dsimp [q_im]; rw [map_sum, eval_eq, Complex.im_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [eval_monomial, Finsupp.prod]
    have hpr : (∏ i ∈ s.support, ((y i : ℂ)) ^ s i) = ((∏ i ∈ s.support, y i ^ s i : ℝ) : ℂ) := by
      norm_cast
    rw [hpr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hq_re_ev : ∀ y : ι → ℝ, eval y q = (eval (fun i ↦ (y i : ℂ)) pN).re := fun y ↦ by
    dsimp [q]; rw [map_sum, eval_eq, Complex.re_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [eval_monomial, Finsupp.prod]
    have hpr : (∏ i ∈ s.support, ((y i : ℂ)) ^ s i) = ((∏ i ∈ s.support, y i ^ s i : ℝ) : ℂ) := by
      norm_cast
    rw [hpr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hq_im0 : q_im = 0 :=
    mvpoly_real_eq_zero_of_eval_pos_orthant fun y hy ↦ (hq_im_ev y).trans (hpN_pos y hy).1
  have hpN_eq : pN = q.map (algebraMap ℝ ℂ) := by
    ext s
    have him_s : (pN.coeff s).im = 0 := by
      by_cases hs : s ∈ pN.support
      · have h := congrArg (fun f : MvPolynomial ι ℝ ↦ f.coeff s) hq_im0
        simpa [q_im, coeff_sum, coeff_monomial, hs] using h
      · rw [notMem_support_iff.mp hs, Complex.zero_im]
    rw [coeff_map]; dsimp [q]; rw [coeff_sum]
    by_cases hs : s ∈ pN.support
    · simp only [coeff_monomial, sum_ite_eq', hs, ↓reduceIte]
      exact Complex.ext rfl (by simp [him_s])
    · simp [hs, notMem_support_iff.mp hs]
  have hq_hom : q.IsHomogeneous n :=
    IsHomogeneous.of_map Complex.ofReal_injective (hpN_eq ▸ hpN_hom)
  exact ⟨q, hq_hom, hpN_eq, fun y hy ↦ (hq_re_ev y).symm ▸ (hpN_pos y hy).2⟩

private lemma coordSlice_homog_natDegree_and_coeff {ι : Type*} [DecidableEq ι]
    {g : MvPolynomial ι ℝ} {d : ℕ} (hg_hom : g.IsHomogeneous d) (i₀ : ι) (z : ι → ℂ) :
    (coordSlice i₀ z (g.map (algebraMap ℝ ℂ))).natDegree ≤ d ∧
      (coordSlice i₀ z (g.map (algebraMap ℝ ℂ))).coeff d =
        (g.coeff (Finsupp.single i₀ d) : ℂ) := by
  classical
  have hf_hom : (g.map (algebraMap ℝ ℂ)).IsHomogeneous d := hg_hom.map _
  set f := g.map (algebraMap ℝ ℂ)
  rw [coordSlice_def]
  have hdeg :
      (MvPolynomial.aeval
        (Function.update (fun j ↦ Polynomial.C (z j)) i₀ Polynomial.X) f).natDegree ≤ d := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun s hs ↦ ?_⟩
    have hs_deg : ∑ i ∈ s.support, s i = d := (hf_hom.degree_eq_sum_deg_support hs).symm
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ s.support,
            ((Function.update (fun j ↦ Polynomial.C (z j)) i₀ Polynomial.X i) ^ s i).natDegree
        ≤ ∑ i ∈ s.support, s i := by
          refine sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = i₀ <;> simp [hi]
      _ = d := hs_deg
  refine ⟨hdeg, ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ s ∈ f.support,
      (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (z j)) i₀ Polynomial.X)
        (monomial s (f.coeff s))).coeff d =
        if s = Finsupp.single i₀ d then f.coeff s else 0 := by
    intro s hs
    have hs_deg : ∑ i ∈ s.support, s i = d := (hf_hom.degree_eq_sum_deg_support hs).symm
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      Finsupp.prod]
    by_cases hsi : s i₀ = d
    · have hs_eq : s = Finsupp.single i₀ d := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simpa using hsi
        · rw [Finsupp.single_eq_of_ne hj]
          by_contra hj_ne
          have hmem_j : j ∈ s.support := Finsupp.mem_support_iff.mpr hj_ne
          have hle : s i₀ + s j ≤ ∑ i ∈ s.support, s i := by
            by_cases hmem_i : i₀ ∈ s.support
            · have hsub : ({i₀, j} : Finset ι) ⊆ s.support := by
                intro u hu; simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption
              calc s i₀ + s j = ∑ u ∈ ({i₀, j} : Finset ι), s u := by
                    rw [sum_pair (Ne.symm hj)]
                _ ≤ ∑ u ∈ s.support, s u :=
                    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
            · have : s i₀ = 0 := Finsupp.notMem_support_iff.mp hmem_i
              rw [this, zero_add]
              exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_j
          omega
      subst hs_eq
      simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hsup : (Finsupp.single i₀ d).support = {i₀} := by
          ext j; simp [hd_pos.ne']
        rw [hsup, prod_singleton]; simp
    · have hne_single : s ≠ Finsupp.single i₀ d := fun h ↦ hsi (by simp [h])
      simp only [hne_single, ↓reduceIte]
      have hdeg_lt : (∏ i ∈ s.support,
          (Function.update (fun j ↦ Polynomial.C (z j)) i₀ Polynomial.X i) ^ s i).natDegree
            < d := by
        refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
        by_cases hmem_i : i₀ ∈ s.support
        · rw [← insert_erase hmem_i, sum_insert (notMem_erase _ _)]
          have herase : ∑ x ∈ s.support.erase i₀,
              ((Function.update (fun j ↦ Polynomial.C (z j)) i₀ Polynomial.X x) ^ s x).natDegree
                = 0 := by
            refine sum_eq_zero fun x hx ↦ ?_
            simp [(mem_erase.mp hx).1]
          rw [herase, add_zero]
          simp only [Function.update_self, Polynomial.natDegree_X_pow]
          have : s i₀ ≤ d := by
            rw [← hs_deg]; exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_i
          omega
        · have hall0 : ∑ x ∈ s.support,
              ((Function.update (fun j ↦ Polynomial.C (z j)) i₀ Polynomial.X x) ^ s x).natDegree
                = 0 := by
            refine sum_eq_zero fun x hx ↦ ?_
            have hne : x ≠ i₀ := fun h ↦ hmem_i (h ▸ hx)
            simp [hne]
          have h0 : s i₀ = 0 := Finsupp.notMem_support_iff.mp hmem_i
          rw [hall0]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
  rw [sum_congr rfl hterm]
  by_cases hmem : Finsupp.single i₀ d ∈ f.support
  · rw [sum_eq_single (Finsupp.single i₀ d)]
    · simp [f, coeff_map]
    · intro s _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [sum_eq_zero]
    · have hf0 : f.coeff (Finsupp.single i₀ d) = 0 := notMem_support_iff.mp hmem
      simpa [f, coeff_map] using hf0.symm
    · intro s hs
      by_cases heq : s = Finsupp.single i₀ d
      · subst heq; exact absurd hs hmem
      · simp [heq]

private lemma real_stronglyHStable_single_coeff_pos {κ : Type*} [Finite κ]
    {g : MvPolynomial κ ℝ} {d : ℕ} (hg_hom : g.IsHomogeneous d)
    (hg_ss : (g.map (algebraMap ℝ ℂ)).IsStronglyHStable)
    (hg_pos : ∀ y : κ → ℝ, (∀ i, 0 < y i) → 0 < eval y g) (i₀ : κ) :
    0 < g.coeff (Finsupp.single i₀ d) := by
  classical
  cases nonempty_fintype κ
  have hev_ei : eval (fun k : κ ↦ if k = i₀ then (1 : ℝ) else 0) g =
      g.coeff (Finsupp.single i₀ d) := by
    have hcs := coordSlice_homog_natDegree_and_coeff hg_hom i₀ (fun _ ↦ 0)
    have h0 : ∀ l < d, (coordSlice i₀ (fun _ ↦ 0) (g.map (algebraMap ℝ ℂ))).coeff l = 0 := by
      intro l hl
      by_contra hne_l
      have hhom_ev : ∀ t : ℂ,
          (coordSlice i₀ (fun _ ↦ 0) (g.map (algebraMap ℝ ℂ))).eval t =
            t ^ d * (coordSlice i₀ (fun _ ↦ 0) (g.map (algebraMap ℝ ℂ))).eval 1 := by
        intro t
        rw [eval_coordSlice, eval_coordSlice]
        have hsc : Function.update (fun _ : κ ↦ (0 : ℂ)) i₀ t =
            t • Function.update (fun _ : κ ↦ (0 : ℂ)) i₀ 1 := by
          ext k; by_cases hk : k = i₀ <;> simp [hk]
        rw [hsc, eval_smul_of_isHomogeneous (hg_hom.map _)]
      have hpoly_eq : coordSlice i₀ (fun _ ↦ 0) (g.map (algebraMap ℝ ℂ)) =
          Polynomial.C ((coordSlice i₀ (fun _ ↦ 0) (g.map (algebraMap ℝ ℂ))).eval 1) *
            Polynomial.X ^ d := by
        apply Polynomial.funext
        intro t
        rw [hhom_ev t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, mul_comm]
      have hld : l ≠ d := by omega
      rw [hpoly_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne_l
      simp only [hld, ↓reduceIte, mul_zero] at hne_l
      exact hne_l trivial
    have hev1 : (coordSlice i₀ (fun _ ↦ 0) (g.map (algebraMap ℝ ℂ))).eval 1 =
        (g.coeff (Finsupp.single i₀ d) : ℂ) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hcs.1), sum_eq_single d]
      · simp [hcs.2]
      · intro l hl hne; rw [h0 l (by rw [mem_range] at hl; omega), zero_mul]
      · simp
    rw [eval_coordSlice] at hev1
    have hupd : Function.update (fun _ : κ ↦ (0 : ℂ)) i₀ 1 =
        fun k ↦ ((if k = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      ext k; by_cases hk : k = i₀ <;> simp [hk]
    rw [hupd, eval_map_ofReal] at hev1
    exact Complex.ofReal_injective hev1
  rw [← hev_ei]
  have hnn : 0 ≤ eval (fun k : κ ↦ if k = i₀ then (1 : ℝ) else 0) g := by
    have hfn : (fun ε : ℝ ↦ eval (fun k : κ ↦ if k = i₀ then (1 : ℝ) else ε) g) =
        fun ε ↦ ∑ w ∈ g.support, g.coeff w *
          ∏ k ∈ w.support, (if k = i₀ then (1 : ℝ) else ε) ^ w k :=
      funext fun _ ↦ eval_eq _ g
    have hcont : Continuous fun ε : ℝ ↦ eval (fun k : κ ↦ if k = i₀ then (1 : ℝ) else ε) g := by
      rw [hfn]
      refine continuous_finsetSum _ fun w _ ↦ continuous_const.mul
        (continuous_finsetProd _ fun k _ ↦ by by_cases hk : k = i₀ <;> simp [hk] <;> continuity)
    have hlim := ge_of_tendsto (hcont.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun m : ℕ ↦ (hg_pos _ fun k ↦ by
        by_cases hk : k = i₀
        · simp [hk]
        · simp only [hk, ↓reduceIte]; positivity).le)
    simpa using hlim
  have hne0 : eval (fun k : κ ↦ if k = i₀ then (1 : ℝ) else 0) g ≠ 0 := by
    intro h0
    refine (isStronglyHStable_iff.mp hg_ss).2 (fun k ↦ if k = i₀ then (1 : ℂ) else 0)
      (fun k ↦ by by_cases hk : k = i₀ <;> simp [hk]) ⟨i₀, by simp⟩ ?_
    have h1 : (fun k : κ ↦ if k = i₀ then (1 : ℂ) else 0) =
        fun k ↦ ((if k = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      ext k; by_cases hk : k = i₀ <;> simp [hk]
    rw [h1, eval_map_ofReal, h0, Complex.ofReal_zero]
  exact lt_of_le_of_ne hnn hne0.symm

private lemma real_stronglyHStable_slice_step {κ : Type*} [Finite κ] [DecidableEq κ]
    {g : MvPolynomial κ ℝ} {d r : ℕ} (hg_hom : g.IsHomogeneous d)
    (hg_ss : (g.map (algebraMap ℝ ℂ)).IsStronglyHStable)
    (hg_pos : ∀ y : κ → ℝ, (∀ i, 0 < y i) → 0 < eval y g)
    (i₀ : κ) [Nonempty {i : κ // i ≠ i₀}] (hr_le : r ≤ d) :
    ((specializeZeroAt i₀ ((pderiv i₀)^[r] g)).map (algebraMap ℝ ℂ)).IsStronglyHStable ∧
      ∀ y' : {i : κ // i ≠ i₀} → ℝ, (∀ j, 0 < y' j) →
        0 < eval y' (specializeZeroAt i₀ ((pderiv i₀)^[r] g)) := by
  set gr := specializeZeroAt i₀ ((pderiv i₀)^[r] g)
  have hlead_pos := real_stronglyHStable_single_coeff_pos hg_hom hg_ss hg_pos i₀
  have hgr_eval_C : ∀ z' : {i : κ // i ≠ i₀} → ℂ,
      eval z' (gr.map (algebraMap ℝ ℂ)) =
        (Polynomial.derivative^[r]
          (coordSlice i₀ (fun i ↦ if hi : i = i₀ then 0 else z' ⟨i, hi⟩)
            (g.map (algebraMap ℝ ℂ)))).eval 0 := by
    intro z'
    rw [iterate_derivative_coordSlice_eval_zero]
    dsimp [gr]
    rw [map_specializeZeroAt, map_iterate_pderiv_real i₀ r g, eval_specializeZeroAt]
    have hx_eq : (fun i ↦ if hi : i = i₀ then (0 : ℂ) else z' ⟨i, hi⟩) =
        Function.update (fun i ↦ if hi : i = i₀ then (0 : ℂ) else z' ⟨i, hi⟩) i₀ 0 := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [← hx_eq]
  have hgr_ev_ne : ∀ z' : {i : κ // i ≠ i₀} → ℂ,
      (∀ j, 0 ≤ (z' j).re) → (∃ j, 0 < (z' j).re) →
        eval z' (gr.map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro z' hz'_nn ⟨j₀, hj₀⟩
    rw [hgr_eval_C]
    set z_ext : κ → ℂ := fun i ↦ if hi : i = i₀ then 0 else z' ⟨i, hi⟩
    set P := coordSlice i₀ z_ext (g.map (algebraMap ℝ ℂ))
    have hP_hur : PaperLib.Polynomial.IsHurwitz P :=
      PaperLib.Polynomial.isHurwitz_complex_iff.mpr fun w hw ↦ by
        rw [eval_coordSlice]
        refine (isStronglyHStable_iff.mp hg_ss).2 _ (fun k ↦ ?_) ⟨j₀.1, by simp [z_ext, j₀.2, hj₀]⟩
        by_cases hk : k = i₀ <;> simp [z_ext, hk, hw, hz'_nn]
    have hP_cs := coordSlice_homog_natDegree_and_coeff hg_hom i₀ z_ext
    have hP_deg : P.natDegree = d :=
      le_antisymm hP_cs.1 (Polynomial.le_natDegree_of_ne_zero
        (hP_cs.2.symm ▸ Complex.ofReal_ne_zero.mpr hlead_pos.ne'))
    have hiter_hur : ∀ l ≤ d, PaperLib.Polynomial.IsHurwitz (Polynomial.derivative^[l] P) ∧
        (Polynomial.derivative^[l] P).natDegree = d - l := by
      intro l hl
      induction l with
      | zero => exact ⟨hP_hur, by simp [hP_deg]⟩
      | succ l ihl =>
        obtain ⟨hh, hdl⟩ := ihl (by omega)
        rw [Function.iterate_succ_apply']
        refine ⟨hh.derivative (by omega), ?_⟩
        set Q := Polynomial.derivative^[l] P
        refine le_antisymm (Q.natDegree_derivative_le.trans (by omega))
          (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [Polynomial.coeff_derivative, show d - (l + 1) + 1 = d - l by omega, ← hdl]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh.ne_zero)
          (by exact_mod_cast (show d - (l + 1) + 1 ≠ 0 by omega))
    exact (hiter_hur r hr_le).1.eval_ne_zero (by simp)
  refine ⟨isStronglyHStable_iff.mpr ⟨fun h0 ↦ hgr_ev_ne (fun _ ↦ 1) (fun _ ↦ by simp)
    ⟨Classical.arbitrary _, by simp⟩ (by simp [h0]), hgr_ev_ne⟩, ?_⟩
  intro y' hy'
  set y_ext : κ → ℝ := fun i ↦ if hi : i = i₀ then 0 else y' ⟨i, hi⟩
  set P_C := coordSlice i₀ (fun i ↦ (y_ext i : ℂ)) (g.map (algebraMap ℝ ℂ))
  set P_R : Polynomial ℝ := ∑ l ∈ range (d + 1),
    Polynomial.C ((eval y' (specializeZeroAt i₀ ((pderiv i₀)^[l] g))) / (l.factorial : ℝ)) *
      Polynomial.X ^ l
  have hP_cs := coordSlice_homog_natDegree_and_coeff hg_hom i₀ (fun i ↦ (y_ext i : ℂ))
  have hP_map : P_R.map (algebraMap ℝ ℂ) = P_C := by
    ext l
    by_cases hl : l ≤ d
    · have hl_mem : l ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hl)
      rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single l (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd hl_mem h)]
      simp only [↓reduceIte]
      have hiter_ev := iterate_derivative_eval_zero_eq_factorial_mul_coeff l P_C
      have hslice_ev : (Polynomial.derivative^[l] P_C).eval 0 =
          (eval y' (specializeZeroAt i₀ ((pderiv i₀)^[l] g)) : ℂ) := by
        rw [iterate_derivative_coordSlice_eval_zero]
        have hupd : Function.update (fun i ↦ (y_ext i : ℂ)) i₀ 0 =
            fun i ↦ ((if hi : i = i₀ then (0 : ℝ) else y' ⟨i, hi⟩ : ℝ) : ℂ) := by
          ext i; by_cases hi : i = i₀ <;> simp [y_ext, hi]
        rw [← map_iterate_pderiv_real i₀ l g, hupd, eval_map_ofReal, ← eval_specializeZeroAt]
      rw [hslice_ev] at hiter_ev
      have hfac0 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      push_cast
      exact (eq_div_of_mul_eq hfac0 (by rw [mul_comm]; exact hiter_ev.symm)).symm
    · have hl_gt : d < l := not_le.mp hl
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hP_cs.1 hl_gt)]
      rw [Polynomial.finsetSum_coeff, sum_eq_zero]
      · simp
      · intro b hb; rw [mem_range] at hb
        have hbl : l ≠ b := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [hbl]
  have hPC_hur : PaperLib.Polynomial.IsHurwitz P_C :=
    PaperLib.Polynomial.isHurwitz_complex_iff.mpr fun w hw ↦ by
    rw [eval_coordSlice]
    let j₀ : {i : κ // i ≠ i₀} := Classical.arbitrary _
    refine (isStronglyHStable_iff.mp hg_ss).2 _ (fun k ↦ ?_) ⟨j₀.1, by simp [y_ext, j₀.2, hy' j₀]⟩
    by_cases hk : k = i₀ <;> simp [y_ext, hk, hw, (hy' _).le]
  have hPR_deg : P_R.natDegree = d := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := algebraMap ℝ ℂ)
      Complex.ofReal_injective P_R, hP_map]
    exact le_antisymm hP_cs.1 (Polynomial.le_natDegree_of_ne_zero
      (hP_cs.2.symm ▸ Complex.ofReal_ne_zero.mpr hlead_pos.ne'))
  have hPR_lead : 0 < P_R.coeff P_R.natDegree := by
    rw [hPR_deg]
    have hc : (P_R.coeff d : ℂ) = (g.coeff (Finsupp.single i₀ d) : ℂ) := by
      have h1 := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff d) hP_map
      rw [Polynomial.coeff_map] at h1
      exact h1.trans hP_cs.2
    exact (Complex.ofReal_injective hc).symm ▸ hlead_pos
  have hPR_pos := (hP_map ▸ hPC_hur).coeff_pos_of_map_real hPR_lead r (hPR_deg ▸ hr_le)
  have hr_mem : r ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hr_le)
  have hPR_r : P_R.coeff r = eval y' gr / (r.factorial : ℝ) := by
    dsimp [P_R, gr]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single r (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd hr_mem h)]
    simp only [↓reduceIte]
  rw [hPR_r] at hPR_pos
  exact (div_pos_iff_of_pos_right (by positivity)).mp hPR_pos

private lemma coeff_pos_of_real_stronglyHStable {ι : Type u} [Finite ι] [Nonempty ι]
    {q : MvPolynomial ι ℝ} {n : ℕ} (hq_hom : q.IsHomogeneous n)
    (hq_ss : (q.map (algebraMap ℝ ℂ)).IsStronglyHStable)
    (hq_pos : ∀ y : ι → ℝ, (∀ i, 0 < y i) → 0 < eval y q) :
    ∀ s : ι →₀ ℕ, (s.sum fun _ k ↦ k) = n → 0 < q.coeff s := by
  classical
  cases nonempty_fintype ι
  suffices ∀ m : ℕ, 1 ≤ m → ∀ {κ : Type u} [Fintype κ], Fintype.card κ = m →
      ∀ d : ℕ, ∀ g : MvPolynomial κ ℝ, g.IsHomogeneous d →
      (g.map (algebraMap ℝ ℂ)).IsStronglyHStable →
      (∀ y : κ → ℝ, (∀ i, 0 < y i) → 0 < eval y g) →
      ∀ s : κ →₀ ℕ, (s.sum fun _ k ↦ k) = d → 0 < g.coeff s from
    this (Fintype.card ι) Fintype.card_pos rfl n q hq_hom hq_ss hq_pos
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro κ _ hcard d g hg_hom _ hg_pos s hs
    obtain ⟨k₀, hk₀⟩ := Fintype.card_eq_one_iff.mp hcard
    have hs_eq : s = Finsupp.single k₀ d := by
      apply Finsupp.ext; intro i
      rw [hk₀ i, Finsupp.single_eq_same]
      have huniv : (univ : Finset κ) = {k₀} := by ext j; simp [hk₀ j]
      have hsum : (s.sum fun _ k ↦ k) = s k₀ := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), huniv, sum_singleton]
      omega
    subst hs_eq
    have hev1 : eval (fun _ : κ ↦ (1 : ℝ)) g = g.coeff (Finsupp.single k₀ d) := by
      have huniv : (univ : Finset κ) = {k₀} := by ext j; simp [hk₀ j]
      rw [eval_eq]
      by_cases hm_sup : Finsupp.single k₀ d ∈ g.support
      · rw [sum_eq_single (Finsupp.single k₀ d)]
        · simp
        · intro t ht hne; exfalso; apply hne
          have hdt : (t.sum fun _ k ↦ k) = d := (hg_hom.degree_eq_sum_deg_support ht).symm
          apply Finsupp.ext; intro i
          rw [hk₀ i, Finsupp.single_eq_same]
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), huniv, sum_singleton] at hdt
          exact hdt
        · intro h; exact absurd hm_sup h
      · rw [sum_eq_zero, notMem_support_iff.mp hm_sup]
        intro t ht; exfalso; apply hm_sup
        have hdt : (t.sum fun _ k ↦ k) = d := (hg_hom.degree_eq_sum_deg_support ht).symm
        have hteq : t = Finsupp.single k₀ d := by
          apply Finsupp.ext; intro i
          rw [hk₀ i, Finsupp.single_eq_same]
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), huniv, sum_singleton] at hdt
          exact hdt
        rwa [← hteq]
    rw [← hev1]; exact hg_pos _ fun _ ↦ one_pos
  | succ m hm1 ih =>
    intro κ _ hcard d g hg_hom hg_ss hg_pos s hs
    have hne_κ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    let i₀ : κ := Classical.arbitrary κ
    have hcard_sub : Fintype.card {i : κ // i ≠ i₀} = m := by
      have := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
      rw [Fintype.card_option] at this; omega
    have hne_sub : Nonempty {i : κ // i ≠ i₀} := Fintype.card_pos_iff.mp (by omega)
    set r : ℕ := s i₀
    set s' : {i : κ // i ≠ i₀} →₀ ℕ := s.comapDomain Subtype.val Subtype.val_injective.injOn
    have hr_le : r ≤ d := by
      rw [← hs, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
    have hs'_deg : (s'.sum fun _ k ↦ k) = d - r := by
      have hsum_all : (s.sum fun _ k ↦ k) = r + (s'.sum fun _ k ↦ k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i₀), Fintype.sum_option]
        simp [r, s']
      omega
    have hs_decomp : s'.mapDomain Subtype.val + Finsupp.single i₀ r = s := by
      apply Finsupp.ext; intro j
      rcases eq_or_ne j i₀ with rfl | hj
      · have h0 : (s'.mapDomain Subtype.val) i₀ = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
        simp [h0, r]
      · let u : {i : κ // i ≠ i₀} := ⟨j, hj⟩
        change (Finsupp.mapDomain Subtype.val s') u.1 + (Finsupp.single i₀ r) j = s j
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
          Finsupp.single_eq_of_ne hj, add_zero]
        rfl
    set gr : MvPolynomial {i : κ // i ≠ i₀} ℝ := specializeZeroAt i₀ ((pderiv i₀)^[r] g)
    have hgr_coeff : gr.coeff s' = (r.factorial : ℝ) * g.coeff s := by
      dsimp [gr]
      rw [coeff_specializeZeroAt, coeff_iterate_pderiv_of_eq_zero i₀ r g, hs_decomp]
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
    have hgr_hom : gr.IsHomogeneous (d - r) := by
      have hiter_hom : ∀ l ≤ d, ((pderiv i₀)^[l] g).IsHomogeneous (d - l) := by
        intro l hl
        induction l with
        | zero => simpa using hg_hom
        | succ l ihl =>
          rw [Function.iterate_succ_apply']
          have hsub : d - l = (d - (l + 1)) + 1 := by omega
          exact (hsub ▸ ihl (by omega)).pderiv (i := i₀)
      exact (hiter_hom r hr_le).specializeZeroAt i₀
    obtain ⟨hgr_ss, hgr_pos⟩ := real_stronglyHStable_slice_step hg_hom hg_ss hg_pos i₀ hr_le
    have hpos_gr := ih hcard_sub (d - r) gr hgr_hom hgr_ss hgr_pos s' hs'_deg
    rw [hgr_coeff] at hpos_gr
    exact pos_of_mul_pos_right hpos_gr (Nat.cast_nonneg _)

/-- If `p` is homogeneous of degree `n` and strongly H-stable on a nonempty finite variable set `ι`,
then for every `x ∈ ℝ_{>0}^ι`, `p(x)⁻¹ • p` has real coefficients that are strictly positive on all
degree-`n` monomials. -/
theorem IsHomogeneous.coeff_div_eval_pos_of_isStronglyHStable {ι : Type*} [Finite ι] [Nonempty ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous n) (hp : p.IsStronglyHStable)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ q : MvPolynomial ι ℝ, q.IsHomogeneous n ∧
      C (eval (fun i ↦ (x i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ) ∧
      ∀ s : ι →₀ ℕ, (s.sum fun _ k ↦ k) = n → 0 < q.coeff s := by
  obtain ⟨q, hq_hom, hq_eq, hq_pos⟩ := exists_real_homog_of_isHStable hp_hom hp.isHStable hx
  have hx_ne : eval (fun i ↦ (x i : ℂ)) p ≠ 0 :=
    hp.isHStable.eval_ne_zero fun i ↦ by simpa using hx i
  have hq_ss : (q.map (algebraMap ℝ ℂ)).IsStronglyHStable := by
    rw [← hq_eq, isStronglyHStable_iff]
    refine ⟨mul_ne_zero (by simp [hx_ne]) hp.ne_zero, fun z hz hex ↦ ?_⟩
    rw [map_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hx_ne) ((isStronglyHStable_iff.mp hp).2 z hz hex)
  exact ⟨q, hq_hom, hq_eq, coeff_pos_of_real_stronglyHStable hq_hom hq_ss hq_pos⟩

private lemma continuous_coeff_compLinearMatrix {ι κ : Type*} [Fintype κ]
    {A : ℝ → Matrix ι κ ℝ} (hA : ∀ i j, Continuous fun ε ↦ A ε i j)
    (f : MvPolynomial ι ℂ) :
    ∀ s : κ →₀ ℕ, Continuous fun ε : ℝ ↦ (compLinearMatrix (A ε) f).coeff s := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro s
    have hfn : (fun ε : ℝ ↦ (compLinearMatrix (A ε) (C c)).coeff s) =
        fun _ ↦ (C c : MvPolynomial κ ℂ).coeff s :=
      funext fun ε ↦ by rw [compLinearMatrix_def, aeval_C, algebraMap_eq]
    rw [hfn]
    exact continuous_const
  | add f₁ f₂ ih₁ ih₂ =>
    intro s
    have hfn : (fun ε : ℝ ↦ (compLinearMatrix (A ε) (f₁ + f₂)).coeff s) =
        fun ε ↦ (compLinearMatrix (A ε) f₁).coeff s + (compLinearMatrix (A ε) f₂).coeff s :=
      funext fun ε ↦ by
        rw [compLinearMatrix_def, compLinearMatrix_def, compLinearMatrix_def, map_add]
        exact Finsupp.add_apply _ _ s
    rw [hfn]
    exact (ih₁ s).add (ih₂ s)
  | mul_X f₁ i ih =>
    intro s
    have hfn : (fun ε : ℝ ↦ (compLinearMatrix (A ε) (f₁ * X i)).coeff s) =
        fun ε ↦ ∑ uv ∈ Finset.antidiagonal s, (compLinearMatrix (A ε) f₁).coeff uv.1 *
          (∑ j : κ, C (A ε i j : ℂ) * X j).coeff uv.2 :=
      funext fun ε ↦ by
        rw [compLinearMatrix_def, compLinearMatrix_def, map_mul, aeval_X, coeff_mul]
    rw [hfn]
    refine continuous_finsetSum _ fun uv _ ↦ (ih uv.1).mul ?_
    simp only [coeff_sum, coeff_C_mul, coeff_X]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (Complex.continuous_ofReal.comp (hA i j)).mul continuous_const

/-- If `p` is homogeneous of degree `n` and H-stable on a finite variable set `ι`, then for every
`x ∈ ℝ_{>0}^ι`, `p(x)⁻¹ • p` has real nonnegative coefficients. -/
theorem IsHomogeneous.coeff_div_eval_nonneg_of_isHStable {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous n) (hp : p.IsHStable)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ q : MvPolynomial ι ℝ, q.IsHomogeneous n ∧
      C (eval (fun i ↦ (x i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ) ∧
      ∀ s : ι →₀ ℕ, 0 ≤ q.coeff s := by
  classical
  cases nonempty_fintype ι
  obtain ⟨q, hq_hom, hq_eq, _⟩ := exists_real_homog_of_isHStable hp_hom hp hx
  refine ⟨q, hq_hom, hq_eq, fun s ↦ ?_⟩
  by_cases hemp : IsEmpty ι
  · have hs0 : s = 0 := Finsupp.ext fun i ↦ hemp.elim i
    subst hs0
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hq1 : eval x q = 1 := by
        have := congrArg (eval (fun i ↦ (x i : ℂ))) hq_eq
        rw [map_mul, eval_C, inv_mul_cancel₀ (hp.eval_ne_zero fun i ↦ hemp.elim i),
          eval_map_ofReal] at this
        exact Complex.ofReal_injective this.symm
      have hq_c : q = C (q.coeff 0) := by
        ext t; have ht0 : t = 0 := Finsupp.ext fun i ↦ hemp.elim i; subst ht0; simp
      rw [hq_c, eval_C] at hq1; linarith
    · by_contra hneg
      have hm0 : (0 : ι →₀ ℕ) ∈ q.support := mem_support_iff.mpr (by linarith)
      have := hq_hom.degree_eq_sum_deg_support hm0
      simp only [Finsupp.support_zero, sum_empty] at this; omega
  · rw [not_isEmpty_iff] at hemp
    by_cases hs_deg : (s.sum fun _ k ↦ k) = n
    · have card_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      let J : Matrix ι ι ℝ := Matrix.of fun i j ↦ x i / ((Fintype.card ι : ℝ) * x j)
      have hJ_pos : ∀ i j, 0 < J i j := fun i j ↦ by
        dsimp [J]; have := hx i; have := hx j; positivity
      have hJx : ∀ i, ∑ j : ι, J i j * x j = x i := fun i ↦ by
        dsimp [J]
        have hterm : ∀ j : ι, x i / ((Fintype.card ι : ℝ) * x j) * x j =
            x i / (Fintype.card ι : ℝ) := fun j ↦ by have := (hx j).ne'; field_simp
        simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul]
        field_simp [card_pos.ne']
      let A : ℝ → Matrix ι ι ℝ := fun ε ↦ 1 + ε • J
      have hx_ne : eval (fun i ↦ (x i : ℂ)) p ≠ 0 :=
        hp.eval_ne_zero fun i ↦ by simpa using hx i
      have hqC_st : (q.map (algebraMap ℝ ℂ)).IsHStable := by
        rw [← hq_eq, isHStable_iff]
        exact fun z hz ↦ by
          rw [map_mul, eval_C]
          exact mul_ne_zero (inv_ne_zero hx_ne) (hp.eval_ne_zero hz)
      have hq_x : eval (fun i ↦ (x i : ℂ)) (q.map (algebraMap ℝ ℂ)) = 1 := by
        rw [← hq_eq, map_mul, eval_C]
        exact inv_mul_cancel₀ hx_ne
      have hpos_eps : ∀ ε : ℝ, 0 < ε →
          0 < ((MvPolynomial.compLinearMatrix (A ε) (q.map (algebraMap ℝ ℂ))).coeff s).re := by
        intro ε hε
        have hA_pos : ∀ i j, 0 < A ε i j := fun i j ↦ by
          dsimp [A]; by_cases hij : i = j
          · subst hij; simp only [Matrix.one_apply_eq]
            exact add_pos zero_lt_one (mul_pos hε (hJ_pos i i))
          · simp only [Matrix.one_apply_ne hij, zero_add]
            exact mul_pos hε (hJ_pos i j)
        have hss := hqC_st.isStronglyHStable_compLinearMatrix_of_pos hA_pos
        have hhom_eps := (hq_hom.map (algebraMap ℝ ℂ)).compLinearMatrix (A ε)
        obtain ⟨q_eps, _, hq_eps_eq, hq_eps_pos⟩ :=
          hhom_eps.coeff_div_eval_pos_of_isStronglyHStable hss hx
        have hev_eps : eval (fun i ↦ (x i : ℂ))
            (MvPolynomial.compLinearMatrix (A ε) (q.map (algebraMap ℝ ℂ))) =
              ((1 + ε : ℝ) : ℂ) ^ n := by
          rw [eval_compLinearMatrix]
          have hAx : (fun i ↦ ∑ j : ι, (A ε i j : ℂ) * (x j : ℂ)) =
              ((1 + ε : ℝ) : ℂ) • fun i ↦ (x i : ℂ) := by
            ext i; dsimp [A]; push_cast
            simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
            have h1 : ∑ j : ι, ((1 : Matrix ι ι ℝ) i j : ℂ) * (x j : ℂ) = (x i : ℂ) := by
              rw [sum_eq_single i]
              · simp
              · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
              · simp
            have h2 : ∑ j : ι, (J i j : ℂ) * (x j : ℂ) = (x i : ℂ) := by exact_mod_cast hJx i
            rw [h1, h2]; ring
          rw [hAx, eval_smul_of_isHomogeneous (hq_hom.map _), hq_x, mul_one]
        have hcoeff_re :
            ((MvPolynomial.compLinearMatrix (A ε) (q.map (algebraMap ℝ ℂ))).coeff s).re =
              (1 + ε) ^ n * q_eps.coeff s := by
          have hc := congrArg (fun f : MvPolynomial ι ℂ ↦ f.coeff s) hq_eps_eq
          rw [coeff_C_mul, coeff_map, hev_eps] at hc
          have hne_c : ((1 + ε : ℝ) : ℂ) ^ n ≠ 0 :=
            pow_ne_zero n (Complex.ofReal_ne_zero.mpr (by linarith))
          have hc' : (MvPolynomial.compLinearMatrix (A ε) (q.map (algebraMap ℝ ℂ))).coeff s =
              (((1 + ε) ^ n * q_eps.coeff s : ℝ) : ℂ) := by
            have := congrArg (fun w : ℂ ↦ ((1 + ε : ℝ) : ℂ) ^ n * w) hc
            dsimp at this
            rw [← mul_assoc, mul_inv_cancel₀ hne_c, one_mul] at this
            rw [this]; push_cast; rfl
          rw [hc']
          exact Complex.ofReal_re _
        rw [hcoeff_re]
        exact mul_pos (by positivity) (hq_eps_pos s hs_deg)
      have hcont_eps : Continuous fun ε : ℝ ↦
          ((MvPolynomial.compLinearMatrix (A ε) (q.map (algebraMap ℝ ℂ))).coeff s).re :=
        Complex.continuous_re.comp (continuous_coeff_compLinearMatrix
          (fun _ _ ↦ continuous_const.add (continuous_id.mul continuous_const)) _ s)
      have hA0 : MvPolynomial.compLinearMatrix (A 0) (q.map (algebraMap ℝ ℂ)) =
          q.map (algebraMap ℝ ℂ) := by
        have h1 : A 0 = 1 := by ext i j; simp [A]
        rw [h1, compLinearMatrix_def]
        have hsum_X : (fun i : ι ↦ ∑ j : ι, C ((1 : Matrix ι ι ℝ) i j : ℂ) *
            (X j : MvPolynomial ι ℂ)) = X := by
          ext i : 1
          rw [sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
          · simp
        rw [hsum_X, MvPolynomial.aeval_X_left_apply]
      have hlim := ge_of_tendsto (hcont_eps.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun _ : ℕ ↦ (hpos_eps _ (by positivity)).le)
      simpa [hA0, coeff_map] using hlim
    · by_contra hneg
      have hm_s : s ∈ q.support := mem_support_iff.mpr (by linarith)
      exact hs_deg (hq_hom.degree_eq_sum_deg_support hm_s).symm

/-- If a sequence `p_seq` of homogeneous degree-`n` real polynomials with nonnegative coefficients
is H-stable and converges coefficientwise to `p`, then either `p = 0` or `p` is H-stable. -/
theorem IsHomogeneous.eq_zero_or_isHStable_of_tendsto_coeff {ι : Type*} [Finite ι] {n : ℕ}
    {p_seq : ℕ → MvPolynomial ι ℝ} {p : MvPolynomial ι ℝ}
    (hhom_seq : ∀ r, (p_seq r).IsHomogeneous n)
    (hnn_seq : ∀ r s, 0 ≤ (p_seq r).coeff s)
    (hstab_seq : ∀ r, ((p_seq r).map (algebraMap ℝ ℂ)).IsHStable)
    (htend : ∀ s : ι →₀ ℕ, Tendsto (fun r ↦ (p_seq r).coeff s) atTop (𝓝 (p.coeff s))) :
    p = 0 ∨ (p.map (algebraMap ℝ ℂ)).IsHStable := by
  classical
  cases nonempty_fintype ι
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  · right
    have hp_hom : p.IsHomogeneous n := by
      intro s hs
      by_contra hdeg_ne
      have h0 : ∀ r, (p_seq r).coeff s = 0 := fun r ↦ by
        by_contra hne; exact hdeg_ne (hhom_seq r hne)
      have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (p.coeff s)) := by
        simpa [h0] using htend s
      exact hs (tendsto_nhds_unique hlim tendsto_const_nhds)
    have hp_nn : ∀ s, 0 ≤ p.coeff s := fun s ↦
      ge_of_tendsto (htend s) (Eventually.of_forall fun r ↦ hnn_seq r s)
    let S : Finset (ι →₀ ℕ) :=
      (Fintype.piFinset fun _ : ι ↦ range (n + 1)).image Finsupp.equivFunOnFinite.symm
    have hmem_S : ∀ {q : MvPolynomial ι ℝ}, q.IsHomogeneous n → q.support ⊆ S := by
      intro q hq s hs
      have hdeg : (s.sum fun _ k ↦ k) = n := (hq.degree_eq_sum_deg_support hs).symm
      refine mem_image.mpr ⟨s, Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr ?_, by simp⟩
      have hle : s i ≤ n := by
        rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      omega
    have htend_eval : ∀ z : ι → ℂ,
        Tendsto (fun r ↦ eval z ((p_seq r).map (algebraMap ℝ ℂ))) atTop
          (𝓝 (eval z (p.map (algebraMap ℝ ℂ)))) := by
      intro z
      have hev_eq : ∀ q : MvPolynomial ι ℝ, q.IsHomogeneous n →
          eval z (q.map (algebraMap ℝ ℂ)) =
            ∑ s ∈ S, (q.coeff s : ℂ) * ∏ i ∈ s.support, z i ^ s i := by
        intro q hq
        rw [eval_eq, sum_subset (s₁ := (q.map (algebraMap ℝ ℂ)).support) (s₂ := S)]
        · exact sum_congr rfl fun s _ ↦ by simp [coeff_map]
        · intro s hs
          rw [mem_support_iff, coeff_map] at hs
          exact hmem_S hq (mem_support_iff.mpr (fun h0 ↦ hs (by simp [h0])))
        · intro s _ hs
          rw [notMem_support_iff] at hs
          rw [hs, zero_mul]
      simp_rw [hev_eq _ (hhom_seq _), hev_eq p hp_hom]
      refine tendsto_finsetSum S fun s _ ↦ ?_
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (htend s)).mul tendsto_const_nhds
    rw [isHStable_iff]
    intro z hz
    have hbound : ‖eval (fun i ↦ ((z i).re : ℂ)) (p.map (algebraMap ℝ ℂ))‖ ≤
        ‖eval z (p.map (algebraMap ℝ ℂ))‖ := by
      refine le_of_tendsto_of_tendsto
        (continuous_norm.continuousAt.tendsto.comp (htend_eval (fun i ↦ ((z i).re : ℂ))))
        (continuous_norm.continuousAt.tendsto.comp (htend_eval z))
        (Eventually.of_forall fun r ↦ ?_)
      exact ((hhom_seq r).map _).norm_eval_ge_norm_eval_re_of_isHStable (hstab_seq r)
        fun i ↦ (hz i).le
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, p.coeff s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hp0 (MvPolynomial.ext _ _ hall)
    have hs₀_pos : 0 < p.coeff s₀ := lt_of_le_of_ne (hp_nn s₀) hs₀.symm
    have hre_pos : 0 < eval (fun i ↦ (z i).re) p := by
      rw [eval_eq]
      refine lt_of_lt_of_le (b := p.coeff s₀ * ∏ i ∈ s₀.support, (z i).re ^ s₀ i) ?_ ?_
      · exact mul_pos hs₀_pos (prod_pos fun i _ ↦ pow_pos (hz i) _)
      · exact single_le_sum (fun s _ ↦ mul_nonneg (hp_nn s)
          (prod_nonneg fun i _ ↦ pow_nonneg (hz i).le _)) (mem_support_iff.mpr hs₀)
    have hev_re : eval (fun i ↦ ((z i).re : ℂ)) (p.map (algebraMap ℝ ℂ)) =
        (eval (fun i ↦ (z i).re) p : ℂ) := eval_map_ofReal p _
    rw [hev_re, Complex.norm_real, Real.norm_of_nonneg hre_pos.le] at hbound
    intro h0; rw [h0, norm_zero] at hbound; linarith

/-! ### Boundary derivative closure (`pderivZeroAt`) -/

/-- If `p` is homogeneous of degree `n + 1` and H-stable, then `pderivZeroAt k p` is either `0` or
H-stable. -/
theorem IsHomogeneous.pderivZeroAt_eq_zero_or_isHStable {ι : Type*} [DecidableEq ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous (n + 1)) (hp : p.IsHStable)
    (k : ι) :
    MvPolynomial.pderivZeroAt k p = 0 ∨ (MvPolynomial.pderivZeroAt k p).IsHStable := by
  have hhp : p.IsHalfPlaneStable := hp_hom.isHStable_iff_isHalfPlaneStable.mp hp
  have hren : rename Subtype.val (MvPolynomial.pderivZeroAt k p) =
      coordSpecialize k (0 : ℂ) (pderiv k p) := by
    rw [pderivZeroAt_def]
    induction (pderiv k p) using MvPolynomial.induction_on with
    | C c => rw [specializeZeroAt_def, coordSpecialize_def, aeval_C, aeval_C, algebraMap_eq,
        algebraMap_eq, rename_C]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [specializeZeroAt_def, map_add, map_add, coordSpecialize_def, map_add,
        ← specializeZeroAt_def, ← specializeZeroAt_def, ← coordSpecialize_def,
        ← coordSpecialize_def, ih₁, ih₂]
    | mul_X f₁ i ih₁ =>
      rw [specializeZeroAt_def, map_mul, aeval_X, map_mul, coordSpecialize_def, map_mul, aeval_X,
        ← specializeZeroAt_def, ← coordSpecialize_def, ih₁]
      congr 1
      by_cases hi : i = k <;> simp [hi, rename_X]
  rcases hhp.pderiv_eq_zero_or_isHalfPlaneStable k with h0 | hpd
  · left; simp [pderivZeroAt_def, h0, specializeZeroAt_def]
  · rcases hpd.coordSpecialize_real_eq_zero_or_isHalfPlaneStable k 0 with hsp0 | hsp
    · left
      exact rename_injective _ Subtype.val_injective (by simpa [hren] using hsp0)
    · right
      have hq_hp : (MvPolynomial.pderivZeroAt k p).IsHalfPlaneStable :=
        (isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective _).mp (hren.symm ▸ hsp)
      exact (hp_hom.pderivZeroAt k).isHStable_iff_isHalfPlaneStable.mpr hq_hp

/-- If `p : MvPolynomial ι ℝ` is homogeneous of degree `n + 1` on a finite set `ι` of cardinality
at least `2`, and `p` is strongly H-stable, then `pderivZeroAt k p` is strongly H-stable. -/
theorem IsHomogeneous.pderivZeroAt_isStronglyHStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {n : ℕ} (hcard : 2 ≤ Fintype.card ι)
    (hp_hom : p.IsHomogeneous (n + 1)) (hp : (p.map (algebraMap ℝ ℂ)).IsStronglyHStable)
    (k : ι) :
    ((MvPolynomial.pderivZeroAt k p).map (algebraMap ℝ ℂ)).IsStronglyHStable := by
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hne_sub : Nonempty {i : ι // i ≠ k} := by
    have := Fintype.card_congr (Equiv.optionSubtypeNe k)
    rw [Fintype.card_option] at this
    exact Fintype.card_pos_iff.mp (by omega)
  have hek_ne : (p.map (algebraMap ℝ ℂ)).coeff (Finsupp.single k (n + 1)) ≠ 0 := by
    obtain ⟨q, _, hq_eq, hq_pos⟩ :=
      (hp_hom.map (algebraMap ℝ ℂ)).coeff_div_eval_pos_of_isStronglyHStable hp (fun _ ↦ one_pos)
    have hdeg_s : ((Finsupp.single k (n + 1)).sum fun _ m ↦ m) = n + 1 :=
      Finsupp.sum_single_index rfl
    have hq_s : 0 < q.coeff (Finsupp.single k (n + 1)) := hq_pos _ hdeg_s
    intro h0
    have hc := congrArg (fun f : MvPolynomial ι ℂ ↦ f.coeff (Finsupp.single k (n + 1))) hq_eq
    rw [coeff_C_mul, h0, mul_zero, coeff_map] at hc
    have hq0 : q.coeff (Finsupp.single k (n + 1)) = 0 := Complex.ofReal_injective hc.symm
    linarith
  have hev_ne : ∀ z' : {i : ι // i ≠ k} → ℂ, (∀ j, 0 ≤ (z' j).re) → (∃ j, 0 < (z' j).re) →
      eval z' ((MvPolynomial.pderivZeroAt k p).map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro z' hz'_nn ⟨j₀, hj₀⟩
    set z_ext : ι → ℂ := fun i ↦ if hi : i = k then 0 else z' ⟨i, hi⟩
    set P := coordSlice k z_ext (p.map (algebraMap ℝ ℂ))
    have hP_hur : PaperLib.Polynomial.IsHurwitz P :=
      PaperLib.Polynomial.isHurwitz_complex_iff.mpr fun w hw ↦ by
        rw [eval_coordSlice]
        refine (isStronglyHStable_iff.mp hp).2 _ (fun i ↦ ?_) ⟨j₀.1, by simp [z_ext, j₀.2, hj₀]⟩
        by_cases hi : i = k <;> simp [z_ext, hi, hw, hz'_nn]
    have hP_cs := coordSlice_homog_natDegree_and_coeff hp_hom k z_ext
    have hP_deg : P.natDegree = n + 1 :=
      le_antisymm hP_cs.1 (Polynomial.le_natDegree_of_ne_zero (by
        rw [hP_cs.2]; simpa [coeff_map] using hek_ne))
    have hd_hur : PaperLib.Polynomial.IsHurwitz P.derivative := hP_hur.derivative (by omega)
    have hd0 : P.derivative.eval 0 ≠ 0 := hd_hur.eval_ne_zero (by simp)
    rw [eval_derivative_coordSlice] at hd0
    have hupd : Function.update z_ext k 0 = z_ext := by
      ext i; by_cases hi : i = k <;> simp [z_ext, hi]
    rw [hupd] at hd0
    have hmap_pd : (MvPolynomial.pderivZeroAt k p).map (algebraMap ℝ ℂ) =
        MvPolynomial.specializeZeroAt k (pderiv k (p.map (algebraMap ℝ ℂ))) := by
      rw [pderivZeroAt_def, map_specializeZeroAt]
      congr 1; ext u
      simp only [coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]
    rw [hmap_pd, eval_specializeZeroAt]
    simpa [z_ext] using hd0
  exact isStronglyHStable_iff.mpr ⟨fun h0 ↦ hev_ne (fun _ ↦ 1) (fun _ ↦ by simp)
    ⟨Classical.arbitrary _, by simp⟩ (by simp [h0]), hev_ne⟩

end MvPolynomial
