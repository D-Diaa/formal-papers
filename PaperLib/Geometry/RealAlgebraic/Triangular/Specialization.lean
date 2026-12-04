module

public import PaperLib.Geometry.RealAlgebraic.Triangular.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Well-Specialization, Border Polynomial Criterion, and Regular Semi-Algebraic Systems

This module develops well-specialization (`PaperLib.MvPolynomial.SpecializesWell`), the
border-polynomial criterion
(`PaperLib.MvPolynomial.IsSquarefreeRegularSystem.specializesWell_of_borderPoly_ne_zero`) via
complex triangular-chain induction and `Complex.re` descent, and regular semi-algebraic systems
(`PaperLib.MvPolynomial.RegularSAS`) with concrete `Fin 2` witnesses, extending
`PaperLib.Geometry.RealAlgebraic.Triangular.Basic`.

## Main declarations

- `PaperLib.MvPolynomial.SpecializesWell`, `PaperLib.MvPolynomial.specializesWell_def`,
  `PaperLib.MvPolynomial.specializesWell_iff`,
  `PaperLib.MvPolynomial.iteratedResultant_pow_of_vars_subset_downward`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.specializesWell_of_borderPoly_ne_zero`:
  well-specialization under border-polynomial nonvanishing and downward variable-filtered
  iterated resultants.
- `PaperLib.MvPolynomial.RegularSAS`, `PaperLib.MvPolynomial.RegularSAS.zeroSet`,
  `PaperLib.MvPolynomial.RegularSAS.zeroSet_def`,
  `PaperLib.MvPolynomial.RegularSAS.mem_zeroSet_iff`,
  `PaperLib.MvPolynomial.RegularSAS.nonempty_zeroSet`,
  `PaperLib.MvPolynomial.RegularSAS.isSemialgebraic_zeroSet`: regular semi-algebraic systems
  `[𝒬, T, P_>]`, nonemptiness, and semialgebraicity.
- `PaperLib.MvPolynomial.regularSASSingletonWitness`,
  `PaperLib.MvPolynomial.regularSASSingletonWitness_zeroSet`,
  `PaperLib.MvPolynomial.regularSASHyperbolaWitness`,
  `PaperLib.MvPolynomial.regularSASHyperbolaWitness_zeroSet`: concrete `d = 0` singleton and
  `d = 1` open-hyperbola witnesses in `RegularSAS 2`.
-/

public section

noncomputable section

open FirstOrder FirstOrder.Language MvPolynomial Set TauCeti

namespace PaperLib.MvPolynomial

/-! ### 1. Well-Specialization and the Border Polynomial Criterion -/

section WellSpecialization

/-- A squarefree regular system `(T, H)` over `k` *specializes well* at `u : Fin (freeVars T).card
→ ℝ` if `specializeFreeHom T u` preserves every main variable and main-variable degree of `T` and
maps `(T, H)` to a squarefree regular system over `ℝ`. -/
def SpecializesWell {k : Type*} [Field k] [Algebra k ℝ] {n : ℕ}
    (T H : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → ℝ) : Prop :=
  let _ := Classical.decEq (MvPolynomial (Fin n) ℝ)
  (∀ t ∈ T, ∀ v : Fin n, mainVar t = some v →
    mainVar (specializeFreeHom T u t) = some v ∧
      degVar v (specializeFreeHom T u t) = degVar v t) ∧
  IsSquarefreeRegularSystem (T.image (specializeFreeHom T u)) (H.image (specializeFreeHom T u))

/-- Definitional equation for `MvPolynomial.SpecializesWell`. -/
theorem specializesWell_def {k : Type*} [Field k] [Algebra k ℝ] {n : ℕ}
    (T H : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → ℝ) :
    SpecializesWell T H u =
      (let _ := Classical.decEq (MvPolynomial (Fin n) ℝ)
       (∀ t ∈ T, ∀ v : Fin n, mainVar t = some v →
         mainVar (specializeFreeHom T u t) = some v ∧
           degVar v (specializeFreeHom T u t) = degVar v t) ∧
       IsSquarefreeRegularSystem (T.image (specializeFreeHom T u))
         (H.image (specializeFreeHom T u))) := by rfl

theorem specializesWell_iff {k : Type*} [Field k] [Algebra k ℝ] {n : ℕ}
    [DecidableEq (MvPolynomial (Fin n) ℝ)]
    {T H : Finset (MvPolynomial (Fin n) k)} {u : Fin (freeVars T).card → ℝ} :
    SpecializesWell T H u ↔
      (∀ t ∈ T, ∀ v : Fin n, mainVar t = some v →
        mainVar (specializeFreeHom T u t) = some v ∧
          degVar v (specializeFreeHom T u t) = degVar v t) ∧
      IsSquarefreeRegularSystem (T.image (specializeFreeHom T u))
        (H.image (specializeFreeHom T u)) := by rw [specializesWell_def]; convert Iff.rfl

private lemma iteratedResultant_pow_left {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (T : Finset (MvPolynomial (Fin n) R)) (hT : IsTriangularSet T) :
    ∀ {e : ℕ}, 1 ≤ e → iteratedResultant (p ^ e) T = iteratedResultant p T ^ e
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | e + 2, _ => by
    rw [pow_succ', iteratedResultant_mul_left hT,
      iteratedResultant_pow_left p T hT (Nat.succ_pos _), pow_succ']; ring

private lemma iteratedResultant_pow_of_vars_subset_downward_aux {R : Type*} [CommRing R]
    [IsDomain R] {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ a b : Fin n, a ≤ b → P b → P a) :
    ∀ (c : ℕ) (T : Finset (MvPolynomial (Fin n) R)) (p : MvPolynomial (Fin n) R),
      T.card ≤ c → IsTriangularSet T → (∀ j ∈ p.vars, P j) → ∃ e : ℕ, 1 ≤ e ∧
        iteratedResultant p T =
          iteratedResultant p (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) ^ e := by
  intro c; induction c with
  | zero =>
    intro T p hcard _ _
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨1, le_rfl, by simp⟩
  | succ c ih =>
    intro T p hcard hT hp; classical
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, wMax, hwMax, hmax⟩ := hT.exists_max_mvar hne
      by_cases hPw : P wMax
      · have hfilt : (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) = T := by
          ext s; simp only [Finset.mem_filter]
          refine ⟨fun h ↦ h.1, fun hs ↦ ?_⟩
          obtain ⟨w, hsw⟩ := Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hT).1 s hs)
          exact ⟨hs, w, hP w wMax (hmax s hs w hsw) hPw, hsw⟩
        exact ⟨1, le_rfl, by rw [hfilt, pow_one]⟩
      · have hw_notMem : wMax ∉ p.vars := fun hmem ↦ hPw (hp wMax hmem)
        have hd_pos : 1 ≤ degVar wMax tMax := degVar_pos_of_mainVar_eq_some hwMax
        have herase_filt : ((T.erase tMax).filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) =
            (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨⟨_, hs⟩, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, w, hPw', hsw⟩ ↦ ⟨⟨?_, hs⟩, w, hPw', hsw⟩⟩
          rintro rfl; rw [hwMax] at hsw; exact hPw ((Option.some.inj hsw) ▸ hPw')
        have hcard' : (T.erase tMax).card ≤ c := by
          have hlt := Finset.card_erase_lt_of_mem htMax; omega
        obtain ⟨e', he', heq⟩ := ih (T.erase tMax) p hcard' (isTriangularSet_erase hT tMax) hp
        refine ⟨e' * degVar wMax tMax, Nat.mul_pos he' hd_pos, ?_⟩
        rw [iteratedResultant_eq_of_max p hT htMax hwMax hmax,
          varResultant_eq_pow_of_notMem_vars hw_notMem,
          iteratedResultant_pow_left p (T.erase tMax) (isTriangularSet_erase hT tMax) hd_pos,
          heq, herase_filt, ← pow_mul]
    · obtain rfl : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne; exact ⟨1, le_rfl, by simp⟩

/-- For a triangular set `T` over an integral domain `R` and a downward-closed predicate
`P : Fin n → Prop`, if all variables of `p` satisfy `P`, then `iteratedResultant p T` is a
positive power of `iteratedResultant p (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w)`. -/
theorem iteratedResultant_pow_of_vars_subset_downward {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ a b : Fin n, a ≤ b → P b → P a)
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    {p : MvPolynomial (Fin n) R} (hp : ∀ j ∈ p.vars, P j) :
    ∃ e : ℕ, 1 ≤ e ∧
      iteratedResultant p T =
        iteratedResultant p (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) ^ e :=
  iteratedResultant_pow_of_vars_subset_downward_aux P hP T.card T p le_rfl hT hp

section DescentAndSpecialization

private lemma ofRealHom_injective : Function.Injective Complex.ofRealHom := Complex.ofReal_injective

private lemma mainVar_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial (Fin n) R) :
    mainVar (p.map f) = mainVar p := by simp only [mainVar_def, vars_map_of_injective p hf]

private lemma degVar_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    {f : R →+* S} (hf : Function.Injective f) (v : Fin n) (p : MvPolynomial (Fin n) R) :
    degVar v (p.map f) = degVar v p := by
  simp [degVar_eq_degreeOf, degreeOf_def, degrees_map_of_injective _ hf]

private lemma splitVarEquiv_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (f : R →+* S) (v : Fin n) (p : MvPolynomial (Fin n) R) :
    splitVarEquiv S v (p.map f) = (splitVarEquiv R v p).map (MvPolynomial.map f) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, map_X, ha, Polynomial.map_mul]
    rcases eq_or_ne j v with rfl | hj
    · simp
    · simp [hj]

private lemma init_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial (Fin n) R) :
    init (p.map f) = (init p).map f := by
  rcases h : mainVar p with _ | v
  · rw [init_eq_of_mainVar_eq_none h,
      init_eq_of_mainVar_eq_none ((mainVar_map_of_injective hf p).trans h)]
  · rw [init_eq_of_mainVar_eq_some h,
      init_eq_of_mainVar_eq_some ((mainVar_map_of_injective hf p).trans h), splitVarEquiv_map,
      Polynomial.leadingCoeff_map_of_injective (MvPolynomial.map_injective f hf),
      MvPolynomial.map_rename]

private lemma mainDeriv_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial (Fin n) R) :
    mainDeriv (p.map f) = (mainDeriv p).map f := by
  rcases h : mainVar p with _ | v
  · rw [mainDeriv_eq_zero_of_mainVar_eq_none h,
      mainDeriv_eq_zero_of_mainVar_eq_none ((mainVar_map_of_injective hf p).trans h), map_zero]
  · rw [mainDeriv_eq_pderiv_of_mainVar_eq_some h,
      mainDeriv_eq_pderiv_of_mainVar_eq_some ((mainVar_map_of_injective hf p).trans h), pderiv_map]

private lemma initProd_image_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {n : ℕ} [DecidableEq (MvPolynomial (Fin n) S)] {f : R →+* S} (hf : Function.Injective f)
    (T : Finset (MvPolynomial (Fin n) R)) :
    initProd (T.image (MvPolynomial.map f)) = (initProd T).map f := by
  rw [initProd_def, initProd_def,
    Finset.prod_image (fun _ _ _ _ hab ↦ MvPolynomial.map_injective f hf hab), map_prod]
  exact Finset.prod_congr rfl fun t _ ↦ init_map_of_injective hf t

private lemma coeff_reMvFun {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (∑ x ∈ q.support, monomial x (q.coeff x).re).coeff d = (q.coeff d).re := by
  classical
  rw [coeff_sum]; simp only [coeff_monomial]
  by_cases hd : d ∈ q.support
  · rw [Finset.sum_eq_single d (fun x _ hx ↦ ite_eq_right hx) (fun h ↦ absurd hd h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun x hx ↦ ite_eq_right (fun (h : x = d) ↦ absurd (h ▸ hx) hd)),
      notMem_support_iff.mp hd, Complex.zero_re]

private def reMv {n : ℕ} : MvPolynomial (Fin n) ℂ →+ MvPolynomial (Fin n) ℝ where
  toFun q := ∑ d ∈ q.support, monomial d (q.coeff d).re
  map_zero' := by simp
  map_add' a b := by
    ext d
    rw [coeff_reMvFun, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Complex.add_re,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_reMvFun, coeff_reMvFun]

private lemma coeff_reMv {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (reMv q).coeff d = (q.coeff d).re := coeff_reMvFun q d

private lemma reMv_map_ofRealHom {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    reMv (p.map Complex.ofRealHom) = p := by
  ext d; rw [coeff_reMv, coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_re]

private lemma reMv_mul_X {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    reMv (q * X i) = reMv q * X i := by
  classical
  ext d; rw [coeff_reMv, coeff_mul_X', coeff_mul_X']
  split_ifs
  · exact (coeff_reMv q _).symm
  · exact Complex.zero_re

private lemma reMv_map_ofRealHom_mul {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℂ) : reMv (p.map Complex.ofRealHom * q) = p * reMv q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    ext d; simp only [map_C, Complex.ofRealHom_eq_coe, coeff_reMv, coeff_C_mul,
      Complex.re_ofReal_mul]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | mul_X a i ha =>
    rw [RingHom.map_mul, map_X, mul_assoc, mul_comm (X i) q, ← mul_assoc, reMv_mul_X, ha,
      mul_assoc, mul_comm (reMv q) (X i), ← mul_assoc]

private lemma mem_satIdeal_of_map_ofRealHom {n : ℕ}
    {S : Finset (MvPolynomial (Fin n) ℝ)} {w : MvPolynomial (Fin n) ℂ}
    (hw : w ∈ satIdeal (S.image (MvPolynomial.map Complex.ofRealHom))) : reMv w ∈ satIdeal S := by
  classical
  obtain ⟨m, hm⟩ := mem_satIdeal_iff.mp hw
  rw [initProd_image_map_of_injective ofRealHom_injective, ← map_pow] at hm
  obtain ⟨f, -, hf_sum⟩ := Submodule.mem_span_finset.mp hm
  refine mem_satIdeal_iff.mpr ⟨m, ?_⟩
  rw [← reMv_map_ofRealHom_mul (initProd S ^ m) w, ← hf_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  change reMv (f (s.map Complex.ofRealHom) * s.map Complex.ofRealHom) ∈ Ideal.span (S : Set _)
  rw [mul_comm, reMv_map_ofRealHom_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span hs)

private lemma mem_satIdeal_image_map_ofRealHom {n : ℕ}
    {S : Finset (MvPolynomial (Fin n) ℝ)} {q : MvPolynomial (Fin n) ℝ} (hq : q ∈ satIdeal S) :
    q.map Complex.ofRealHom ∈ satIdeal (S.image (MvPolynomial.map Complex.ofRealHom)) := by
  classical
  obtain ⟨m, hm⟩ := mem_satIdeal_iff.mp hq
  refine mem_satIdeal_iff.mpr ⟨m, ?_⟩
  rw [initProd_image_map_of_injective ofRealHom_injective, ← map_pow, ← map_mul]
  have hspan : Ideal.map (MvPolynomial.map Complex.ofRealHom) (Ideal.span (S : Set _)) =
      Ideal.span ((S.image (MvPolynomial.map Complex.ofRealHom) :
        Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) := by
    rw [Ideal.map_span, Finset.coe_image]
  rw [← hspan]; exact Ideal.mem_map_of_mem _ hm

private lemma isRegularMod_of_map_ofRealHom {n : ℕ}
    {S : Finset (MvPolynomial (Fin n) ℝ)} {r : MvPolynomial (Fin n) ℝ}
    (hr : IsRegularMod (r.map Complex.ofRealHom)
      (satIdeal (S.image (MvPolynomial.map Complex.ofRealHom)))) : IsRegularMod r (satIdeal S) := by
  refine isRegularMod_iff.mpr ⟨fun hmem ↦ hr.notMem (mem_satIdeal_image_map_ofRealHom hmem),
    fun q hmul ↦ ?_⟩
  have hmul' : r.map Complex.ofRealHom * q.map Complex.ofRealHom ∈
      satIdeal (S.image (MvPolynomial.map Complex.ofRealHom)) := by
    rw [← map_mul]; exact mem_satIdeal_image_map_ofRealHom hmul
  simpa only [reMv_map_ofRealHom] using mem_satIdeal_of_map_ofRealHom (hr.mem_of_mul_mem hmul')

private lemma isSquarefreeRegularSystem_of_image_map_ofRealHom {n : ℕ}
    {T H : Finset (MvPolynomial (Fin n) ℝ)}
    (hℂ : IsSquarefreeRegularSystem (T.image (MvPolynomial.map Complex.ofRealHom))
      (H.image (MvPolynomial.map Complex.ofRealHom))) : IsSquarefreeRegularSystem T H := by
  classical
  have hRC_T : IsRegularChain T := by
    refine isRegularChain_iff.mpr
      ⟨isTriangularSet_iff.mpr ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ hm ↦ ?_⟩, fun t ht v hv ↦ ?_⟩
    · have hs := (isTriangularSet_iff.mp hℂ.isSquarefreeChain.isTriangularSet).1 _
        (Finset.mem_image_of_mem _ ht)
      rwa [mainVar_map_of_injective ofRealHom_injective] at hs
    · exact MvPolynomial.map_injective Complex.ofRealHom ofRealHom_injective
        ((isTriangularSet_iff.mp hℂ.isSquarefreeChain.isTriangularSet).2
          (Finset.mem_image_of_mem _ ht₁) (Finset.mem_image_of_mem _ ht₂)
          (by simp only [mainVar_map_of_injective ofRealHom_injective, hm]))
    · have hbelow : belowMvar (T.image (MvPolynomial.map Complex.ofRealHom)) v =
          (belowMvar T v).image (MvPolynomial.map Complex.ofRealHom) := by
        ext s; simp only [mem_belowMvar_iff, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨t', ht', hst⟩, w, hwv, hsw⟩
          subst hst; rw [mainVar_map_of_injective ofRealHom_injective] at hsw
          exact ⟨t', ⟨ht', w, hwv, hsw⟩, rfl⟩
        · rintro ⟨t', ⟨ht', w, hwv, hsw⟩, rfl⟩
          exact ⟨⟨t', ht', rfl⟩, w, hwv, by rwa [mainVar_map_of_injective ofRealHom_injective]⟩
      have hreg := (isRegularChain_iff.mp hℂ.isRegularChain).2 _ (Finset.mem_image_of_mem _ ht) v
        (by rwa [mainVar_map_of_injective ofRealHom_injective])
      rw [init_map_of_injective ofRealHom_injective, hbelow] at hreg
      exact isRegularMod_of_map_ofRealHom hreg
  refine isSquarefreeRegularSystem_iff.mpr
    ⟨isSquarefreeChain_iff.mpr ⟨hRC_T, fun t ht ↦ ?_⟩,
      isRegularSystem_iff.mpr ⟨hRC_T, fun p hp ↦ ?_⟩⟩
  · have hmd := hℂ.isSquarefreeChain.isRegularMod_mainDeriv (Finset.mem_image_of_mem _ ht)
    rw [mainDeriv_map_of_injective ofRealHom_injective] at hmd
    exact isRegularMod_of_map_ofRealHom hmd
  · exact isRegularMod_of_map_ofRealHom
      (hℂ.isRegularSystem.isRegularMod (Finset.mem_image_of_mem _ hp))

private lemma map_ofRealHom_specializeFreeHom {k : Type*} [CommRing k] [Algebra k ℝ] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → ℝ)
    (p : MvPolynomial (Fin n) k) : (specializeFreeHom T u p).map Complex.ofRealHom =
      specializeFreeHom T (fun i ↦ (u i : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [map_C]; rfl
  | add a b ha hb => simp [ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]; congr 1
    rcases splitCoordsEquiv_cases T v with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
    · simp [Complex.ofRealHom_eq_coe, map_C]
    · simp

private lemma aeval_extendFree_complex_eq {k : Type*} [CommRing k] [Algebra k ℝ] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → ℝ)
    (p : MvPolynomial (Fin n) k) :
    aeval (extendFree T (fun i ↦ (u i : ℂ))) p = ((aeval (extendFree T u) p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; rfl
  | add a b ha hb => simp [ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha, aeval_X, Complex.ofReal_mul]; congr 1
    rcases splitCoordsEquiv_cases T v with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;>
      simp [extendFree_def]

private lemma pderiv_specializeFreeHom {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
    {n : ℕ} (T : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → K)
    {v : Fin n} (hv : v ∈ algVars T) (p : MvPolynomial (Fin n) k) :
    pderiv v (specializeFreeHom T u p) = specializeFreeHom T u (pderiv v p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, pderiv_mul, ha, pderiv_X]
    rcases eq_or_ne j v with rfl | hj
    · rw [specializeFreeHom_X_of_mem_algVars u hv, pderiv_X_self, Pi.single_eq_same, mul_one,
        mul_one, map_add, map_mul, specializeFreeHom_X_of_mem_algVars u hv]
    · have hv_not : v ∉ (specializeFreeHom T u (X j)).vars := by
        rcases subsingleton_or_nontrivial K with _ | _
        · rw [Subsingleton.elim (specializeFreeHom T u (X j)) 0]; simp
        · intro hmem
          rcases splitCoordsEquiv_cases T j with ⟨i', _, rfl⟩ | ⟨j', _, hje⟩
          · simp at hmem
          · subst hje; rw [specializeFreeHom_X_algEmb, vars_X, Finset.mem_singleton] at hmem
            exact hj hmem.symm
      have hpd0 : pderiv v (specializeFreeHom T u (X j)) = 0 :=
        pderiv_eq_zero_of_notMem_vars hv_not
      simp [hj, hpd0]

private lemma isRegularMod_of_forall_quasiComponent_ne_zero {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) ℂ)} (hT : IsSquarefreeChain T)
    {r : MvPolynomial (Fin n) ℂ} (hr : ∀ x ∈ quasiComponent ℂ T, eval x r ≠ 0) :
    IsRegularMod r (satIdeal T) := by
  classical
  have hvan : vanishingIdeal ℂ (quasiComponent ℂ T) = satIdeal T := by
    rw [vanishingIdeal_quasiComponent_eq_radical_satIdeal, hT.isRadical_satIdeal.radical]
  refine isRegularMod_iff.mpr ⟨fun hr_mem ↦ ?_, fun q hmul ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hT.isRegularChain.quasiComponent_nonempty (K := ℂ)
    exact hr x hx (aeval_eq_zero_of_mem_quasiComponent_of_mem_satIdeal hx hr_mem)
  · rw [← hvan, mem_vanishingIdeal_iff]; intro x hx
    have hmul0 : aeval x (r * q) = 0 := aeval_eq_zero_of_mem_quasiComponent_of_mem_satIdeal hx hmul
    rw [map_mul, mul_eq_zero] at hmul0; exact hmul0.resolve_left (hr x hx)

private lemma specializeFreeHom_mainVar_degVar_init {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] {n : ℕ} (T : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → K)
    {t : MvPolynomial (Fin n) k} (ht : t ∈ T) {v : Fin n} (hv : mainVar t = some v)
    (hinit : specializeFreeHom T u (init t) ≠ 0) :
    mainVar (specializeFreeHom T u t) = some v ∧
      degVar v (specializeFreeHom T u t) = degVar v t ∧
      init (specializeFreeHom T u t) = specializeFreeHom T u (init t) := by
  have hv_alg : v ∈ algVars T := mem_algVars_iff.mpr ⟨t, ht, hv⟩
  let φ' : MvPolynomial {j : Fin n // j ≠ v} k →ₐ[k] MvPolynomial {j : Fin n // j ≠ v} K :=
    MvPolynomial.aeval fun j ↦
      match splitCoordsEquiv T j.1 with | Sum.inl i => C (u i) | Sum.inr _ => X j
  have hren_φ' : ∀ c : MvPolynomial {j : Fin n // j ≠ v} k,
      rename Subtype.val (φ' c) = specializeFreeHom T u (rename Subtype.val c) := fun c ↦ by
    induction c using MvPolynomial.induction_on with
    | C a =>
      have h1 : φ' (C a) = C (algebraMap k K a) := by
        dsimp only [φ']
        rw [aeval_C, IsScalarTower.algebraMap_apply k K (MvPolynomial {j // j ≠ v} K),
          algebraMap_eq]
      have h2 : specializeFreeHom T u (C a) = C (algebraMap k K a) := specializeFreeHom_C T u a
      rw [h1, rename_C, rename_C, h2]
    | add a b ha hb => simp [ha, hb]
    | mul_X a j ha =>
      simp only [map_mul, rename_X, ha]; congr 1
      rcases splitCoordsEquiv_cases T j.1 with ⟨i', h, hj⟩ | ⟨j', h, hj⟩
      · dsimp only [φ']; rw [aeval_X, h, rename_C, hj, specializeFreeHom_X_freeEmb]
      · dsimp only [φ']; rw [aeval_X, h, rename_X, hj, specializeFreeHom_X_algEmb]
  have hsplit : ∀ p : MvPolynomial (Fin n) k,
      splitVarEquiv K v (specializeFreeHom T u p) = (splitVarEquiv k v p).map φ'.toRingHom :=
    fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [specializeFreeHom_C, splitVarEquiv_C, Polynomial.map_C]
        change Polynomial.C (C (algebraMap k K c)) = Polynomial.C (φ' (C c))
        dsimp only [φ']
        rw [aeval_C, IsScalarTower.algebraMap_apply k K (MvPolynomial {j // j ≠ v} K),
          algebraMap_eq]
      | add a b ha hb => simp [ha, hb]
      | mul_X a w ha =>
        simp only [map_mul, Polynomial.map_mul, ha]; congr 1
        rcases eq_or_ne w v with rfl | hw
        · simp [specializeFreeHom_X_of_mem_algVars u hv_alg]
        · simp only [splitVarEquiv_X_ne _ v hw, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          rcases splitCoordsEquiv_cases T w with ⟨i', _, rfl⟩ | ⟨j', _, rfl⟩
          · dsimp only [φ']; rw [aeval_X, splitCoordsEquiv_freeEmb]; simp
          · dsimp only [φ']; rw [aeval_X, splitCoordsEquiv_algEmb]; simp [hw]
  have hlead_ne : φ' (splitVarEquiv k v t).leadingCoeff ≠ 0 := fun h0 ↦
    hinit (by rw [init_eq_of_mainVar_eq_some hv, ← hren_φ', h0, map_zero])
  have hdeg_eq : degVar v (specializeFreeHom T u t) = degVar v t := by
    rw [degVar_def, degVar_def, hsplit t]
    exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ'.toRingHom hlead_ne
  have hv_mem : v ∈ (specializeFreeHom T u t).vars := not_not.mp
    (mt degVar_eq_zero_iff_notMem_vars.mpr
      (hdeg_eq ▸ Nat.ne_of_gt (degVar_pos_of_mainVar_eq_some hv)))
  have hmvar : mainVar (specializeFreeHom T u t) = some v :=
    mainVar_eq_some_iff.mpr ⟨hv_mem, fun j hj ↦ le_of_mem_vars_of_mainVar_eq_some hv
      (Finset.mem_inter.mp (vars_specializeFreeHom_subset T u t hj)).1⟩
  refine ⟨hmvar, hdeg_eq, ?_⟩
  rw [init_eq_of_mainVar_eq_some hmvar, init_eq_of_mainVar_eq_some hv, hsplit t,
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlead_ne, ← hren_φ']; rfl

private lemma vars_iteratedResultant_init_belowMvar_subset_freeVars {k : Type*} [Field k] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) k)} {t : MvPolynomial (Fin n) k} {v : Fin n}
    (ht : mainVar t = some v) : (iteratedResultant (init t) (belowMvar T v)).vars ⊆ freeVars T := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp
    (vars_iteratedResultant_subset_sdiff_eraseNone (init t) (belowMvar T v) hw)
  have hw_lt : w < v := by
    rcases Finset.mem_union.mp hw1 with hwi | hwb
    · exact vars_init_subset ht w hwi
    · obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hwb; exact vars_belowMvar_lt hs hws
  rw [mem_freeVars_iff, mem_algVars_iff]; rintro ⟨s, hsT, hsw⟩
  apply hw2; rw [Finset.mem_eraseNone, Finset.mem_image]
  exact ⟨s, mem_belowMvar_iff.mpr ⟨hsT, w, hw_lt, hsw⟩, hsw⟩

private lemma vars_iteratedResultant_subset_freeVars {k : Type*} [Field k] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) k)) (p : MvPolynomial (Fin n) k) :
    (iteratedResultant p T).vars ⊆ freeVars T := fun w hw ↦
  mem_freeVars_iff.mpr fun hmem ↦ by
    obtain ⟨t, ht, htv⟩ := mem_algVars_iff.mp hmem
    exact notMem_vars_iteratedResultant_of_mainVar_eq_some p ht htv hw

private lemma aeval_extendFree_iteratedResultant_eq_zero {k : Type*} [Field k] [Algebra k ℝ]
    {n : ℕ} {T S : Finset (MvPolynomial (Fin n) k)} (u : Fin (freeVars T).card → ℝ)
    {p : MvPolynomial (Fin n) k} (hp_vars : (iteratedResultant p S).vars ⊆ freeVars T)
    {x : Fin n → ℂ} (hxp : eval x (specializeFreeHom T (fun i ↦ (u i : ℂ)) p) = 0)
    (hxS : ∀ s ∈ S, eval x (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) = 0) :
    aeval (extendFree T u) (iteratedResultant p S) = 0 := by
  let x' := combineVars T (fun i ↦ (u i : ℂ)) (projAlg T x)
  have hres0 : aeval x' (iteratedResultant p S) = 0 := RingHom.mem_ker.mp
    (iteratedResultant_mem_of_mem
      (RingHom.mem_ker.mpr (by rw [← eval_specializeFreeHom_eq_aeval_combineVars]; exact hxp))
      fun s hs ↦ RingHom.mem_ker.mpr
        (by rw [← eval_specializeFreeHom_eq_aeval_combineVars]; exact hxS s hs))
  rw [aeval_combineVars_eq_extendFree_of_vars_subset_freeVars hp_vars,
    aeval_extendFree_complex_eq, Complex.ofReal_eq_zero] at hres0
  exact hres0

private noncomputable def filterLt {R : Type*} [CommSemiring R] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) R)) (m : ℕ) : Finset (MvPolynomial (Fin n) R) :=
  T.filter fun s ↦ ∃ v : Fin n, mainVar s = some v ∧ v.1 < m

private lemma filterLt_eq_belowMvar {R : Type*} [CommSemiring R] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) R)) {v₀ : Fin n} {m : ℕ} (hv₀m : v₀.1 = m) :
    filterLt T m = belowMvar T v₀ := by
  ext s; simp only [filterLt, Finset.mem_filter, mem_belowMvar_iff]
  exact and_congr_right fun _ ↦ exists_congr fun w ↦ by rw [and_comm, ← hv₀m, Fin.lt_def]

private lemma filterLt_succ_eq_insert {R : Type*} [CommSemiring R] {n : ℕ}
    [DecidableEq (MvPolynomial (Fin n) R)] {T : Finset (MvPolynomial (Fin n) R)}
    (hT : IsTriangularSet T) {t : MvPolynomial (Fin n) R} (htT : t ∈ T) {v₀ : Fin n}
    (hv₀ : mainVar t = some v₀) {m : ℕ} (hv₀m : v₀.1 = m) :
    filterLt T (m + 1) = insert t (filterLt T m) := by
  ext s; simp only [filterLt, Finset.mem_filter, Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨hsT, w, hsw, hwm⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hwm with hlt | heq
    · exact Or.inr ⟨hsT, w, hsw, hlt⟩
    · exact Or.inl ((isTriangularSet_iff.mp hT).2 hsT htT
        (hsw.trans ((Fin.ext (heq.trans hv₀m.symm)) ▸ hv₀).symm))
  · rintro (rfl | ⟨hsT, w, hsw, hwm⟩)
    · exact ⟨htT, v₀, hv₀, hv₀m ▸ Nat.lt_succ_self m⟩
    · exact ⟨hsT, w, hsw, Nat.lt_succ_of_lt hwm⟩

private lemma specializesWell_complex_step {k : Type*} [Field k] [CharZero k] [Algebra k ℝ]
    {n : ℕ} {T H : Finset (MvPolynomial (Fin n) k)} (hTH : IsSquarefreeRegularSystem T H)
    {u : Fin (freeVars T).card → ℝ} (hbp : aeval (extendFree T u) (borderPoly T H) ≠ 0) {m : ℕ}
    (ih : (∀ s ∈ filterLt T m, ∀ w : Fin n, mainVar s = some w →
        mainVar (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) = some w ∧
          degVar w (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) = degVar w s ∧
          init (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) =
            specializeFreeHom T (fun i ↦ (u i : ℂ)) (init s)) ∧
      IsSquarefreeChain ((filterLt T m).image (specializeFreeHom T (fun i ↦ (u i : ℂ)))))
    {t : MvPolynomial (Fin n) k} (htT : t ∈ T) {v₀ : Fin n} (hv₀ : mainVar t = some v₀)
    (hv₀m : v₀.1 = m) :
    (∀ s ∈ filterLt T (m + 1), ∀ w : Fin n, mainVar s = some w →
      mainVar (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) = some w ∧
        degVar w (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) = degVar w s ∧
        init (specializeFreeHom T (fun i ↦ (u i : ℂ)) s) =
          specializeFreeHom T (fun i ↦ (u i : ℂ)) (init s)) ∧
    IsSquarefreeChain ((filterLt T (m + 1)).image (specializeFreeHom T (fun i ↦ (u i : ℂ)))) := by
  classical
  let uℂ : Fin (freeVars T).card → ℂ := fun i ↦ (u i : ℂ); let φℂ := specializeFreeHom T uℂ
  have hT_lt_below : filterLt T m = belowMvar T v₀ := filterLt_eq_belowMvar T hv₀m
  have hT_lt_succ : filterLt T (m + 1) = insert t (filterLt T m) :=
    filterLt_succ_eq_insert hTH.isSquarefreeChain.isTriangularSet htT hv₀ hv₀m
  have hT'_sq : IsSquarefreeChain ((filterLt T m).image φℂ) := ih.2
  have hinit_qc : ∀ x ∈ quasiComponent ℂ ((filterLt T m).image φℂ), eval x (φℂ (init t)) ≠ 0 := by
    intro x hx h0
    have hres0 := aeval_extendFree_iteratedResultant_eq_zero u
      (vars_iteratedResultant_init_belowMvar_subset_freeVars hv₀) h0 fun s hs ↦
      (mem_quasiComponent_iff.mp hx).1 (φℂ s) (Finset.mem_image_of_mem _ (hT_lt_below ▸ hs))
    obtain ⟨c, hc⟩ := iteratedResultant_init_dvd_iteratedResultant_mainDeriv
      hTH.isSquarefreeChain.isTriangularSet htT hv₀
    exact aeval_extendFree_iteratedResultant_mainDeriv_ne_zero u hbp htT
      (by rw [hc, map_mul, hres0, zero_mul])
  have hφℂ_init_ne : φℂ (init t) ≠ 0 := by
    obtain ⟨x, hx⟩ := hT'_sq.isRegularChain.quasiComponent_nonempty (K := ℂ)
    exact fun h0 ↦ hinit_qc x hx (by rw [h0, map_zero])
  obtain ⟨ht_mv, ht_deg, ht_init⟩ := specializeFreeHom_mainVar_degVar_init T uℂ htT hv₀ hφℂ_init_ne
  have hinit_reg : IsRegularMod (init (φℂ t)) (satIdeal ((filterLt T m).image φℂ)) :=
    ht_init ▸ isRegularMod_of_forall_quasiComponent_ne_zero hT'_sq hinit_qc
  have hgt : ∀ s' ∈ (filterLt T m).image φℂ, ∀ w : Fin n, mainVar s' = some w → w < v₀ := by
    intro s' hs' w hsw; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨u', hu', hsu'⟩ := (mem_belowMvar_iff.mp (hT_lt_below ▸ hs)).2
    rw [(ih.1 s hs u' hsu').1] at hsw; exact (Option.some.inj hsw) ▸ hu'
  have hRC_succ : IsRegularChain ((filterLt T (m + 1)).image φℂ) := by
    rw [hT_lt_succ, Finset.image_insert]; exact hT'_sq.isRegularChain.insert_gt ht_mv hgt hinit_reg
  have hbelow_succ : belowMvar ((filterLt T (m + 1)).image φℂ) v₀ = (filterLt T m).image φℂ := by
    rw [hT_lt_succ, Finset.image_insert]
    refine belowMvar_insert_of_gt ht_mv fun s' hs' ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨w, hwv, hsw⟩ := (mem_belowMvar_iff.mp (hT_lt_below ▸ hs)).2
    exact ⟨w, hwv, (ih.1 s hs w hsw).1⟩
  have hsq_succ : IsSquarefreeChain ((filterLt T (m + 1)).image φℂ) := by
    rw [isSquarefreeChain_iff_varResultant]
    refine ⟨hRC_succ, fun s' hs' w hsw ↦ ?_⟩
    rw [hT_lt_succ, Finset.image_insert, Finset.mem_insert] at hs'
    rcases hs' with rfl | hs'
    · obtain rfl : v₀ = w := Option.some.inj (ht_mv.symm.trans hsw)
      rw [hbelow_succ]
      refine isRegularMod_of_forall_quasiComponent_ne_zero hT'_sq fun x hx hres ↦ ?_
      have hx_init : eval x (init (φℂ t)) ≠ 0 := ht_init ▸ hinit_qc x hx
      obtain ⟨yv, hyv_md, hyv_t⟩ :=
        (aeval_varResultant_eq_zero_iff x ht_mv (by simpa using hx_init)).mp (by simpa using hres)
      let x₁ : Fin n → ℂ := Function.update x v₀ yv
      have hx₁_md : eval x₁ (φℂ (mainDeriv t)) = 0 := by
        have hmd_eq : φℂ (mainDeriv t) = mainDeriv (φℂ t) := by
          rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hv₀,
            mainDeriv_eq_pderiv_of_mainVar_eq_some ht_mv]
          exact (pderiv_specializeFreeHom T uℂ (mem_algVars_iff.mpr ⟨t, htT, hv₀⟩) t).symm
        rwa [hmd_eq]
      have hx₁_S : ∀ s ∈ filterLt T (m + 1), eval x₁ (φℂ s) = 0 := fun s hs ↦ by
        rw [hT_lt_succ, Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · exact hyv_t
        · have hv_not : v₀ ∉ (φℂ s).vars := fun hmem ↦
            ne_of_lt (vars_belowMvar_lt (hT_lt_below ▸ hs)
              (Finset.mem_inter.mp (vars_specializeFreeHom_subset T uℂ s hmem)).1) rfl
          have heq : ∀ j ∈ (φℂ s).vars, x₁ j = x j := fun j hj ↦
            Function.update_of_ne (fun (h : j = v₀) ↦ hv_not (h ▸ hj)) yv x
          have hev : eval x₁ (φℂ s) = eval x (φℂ s) := by
            change eval₂Hom (RingHom.id ℂ) x₁ (φℂ s) = eval₂Hom (RingHom.id ℂ) x (φℂ s)
            exact eval₂Hom_congr' rfl (fun j hj _ ↦ heq j hj) rfl
          rw [hev]
          exact (mem_quasiComponent_iff.mp hx).1 (φℂ s) (Finset.mem_image_of_mem _ hs)
      let P : Fin n → Prop := fun j ↦ j.1 < m + 1
      obtain ⟨e, he, hpow⟩ := iteratedResultant_pow_of_vars_subset_downward P
        (fun _ _ hab hb ↦ lt_of_le_of_lt (Fin.le_def.mp hab) hb)
        hTH.isSquarefreeChain.isTriangularSet
        (fun j hj ↦ lt_of_le_of_lt (Fin.le_def.mp
          (le_of_mem_vars_of_mainVar_eq_some hv₀ (vars_mainDeriv_subset t hj)))
          (hv₀m ▸ Nat.lt_succ_self m))
      have hfilt_eq : (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) = filterLt T (m + 1) := by
        ext s; simp only [filterLt, P, Finset.mem_filter]
        exact and_congr_right fun _ ↦ exists_congr fun w ↦ and_comm
      rw [hfilt_eq] at hpow
      have hres_sub := (vars_iteratedResultant_subset_freeVars T (mainDeriv t))
      have hres0_sub :
          (iteratedResultant (mainDeriv t) (filterLt T (m + 1))).vars ⊆ freeVars T := by
        intro v hv; apply hres_sub
        have hdeg : degVar v (iteratedResultant (mainDeriv t) T) =
            e * degVar v (iteratedResultant (mainDeriv t) (filterLt T (m + 1))) := by
          rw [hpow, degVar_def, degVar_def, map_pow, Polynomial.natDegree_pow]
        have hva : degVar v (iteratedResultant (mainDeriv t) (filterLt T (m + 1))) ≠ 0 :=
          mt degVar_eq_zero_iff_notMem_vars.mp (not_not.mpr hv)
        exact not_not.mp (mt degVar_eq_zero_iff_notMem_vars.mpr
          (hdeg ▸ Nat.mul_ne_zero (Nat.ne_of_gt he) hva))
      have hres0 := aeval_extendFree_iteratedResultant_eq_zero u hres0_sub hx₁_md hx₁_S
      exact aeval_extendFree_iteratedResultant_mainDeriv_ne_zero u hbp htT
        (by rw [hpow, map_pow, hres0, zero_pow (Nat.ne_of_gt he)])
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
      obtain ⟨w', hw', hsw'⟩ := (mem_belowMvar_iff.mp (hT_lt_below ▸ hs)).2
      have hw_lt : w < v₀ := by rw [(ih.1 s hs w' hsw').1] at hsw; exact Option.some.inj hsw ▸ hw'
      have hbelow_eq : belowMvar ((filterLt T (m + 1)).image φℂ) w =
          belowMvar ((filterLt T m).image φℂ) w := by
        ext q
        rw [hT_lt_succ, Finset.image_insert, mem_belowMvar_iff, mem_belowMvar_iff,
          Finset.mem_insert]
        refine ⟨?_, fun ⟨hq, h⟩ ↦ ⟨Or.inr hq, h⟩⟩
        rintro ⟨rfl | hq, u', hu'w, hqu'⟩
        · rw [ht_mv] at hqu'
          exact absurd (hu'w.trans hw_lt) (Option.some.inj hqu' ▸ lt_irrefl v₀)
        · exact ⟨hq, u', hu'w, hqu'⟩
      rw [hbelow_eq]
      exact (isSquarefreeChain_iff_varResultant.mp hT'_sq).2 (φℂ s)
        (Finset.mem_image_of_mem _ hs) w hsw
  refine ⟨fun s hs w hsw ↦ ?_, hsq_succ⟩
  rw [hT_lt_succ, Finset.mem_insert] at hs
  rcases hs with rfl | hs
  · obtain rfl : v₀ = w := Option.some.inj (hv₀.symm.trans hsw); exact ⟨ht_mv, ht_deg, ht_init⟩
  · exact ih.1 s hs w hsw

/-- **Border Polynomial Well-Specialization Criterion**: if `(T, H)` is a squarefree regular
system over a characteristic-zero subfield `k` of `ℝ` and `borderPoly T H` does not vanish at
`extendFree T u`, then `(T, H)` specializes well at `u`. -/
theorem IsSquarefreeRegularSystem.specializesWell_of_borderPoly_ne_zero {k : Type*} [Field k]
    [CharZero k] [Algebra k ℝ] {n : ℕ} {T H : Finset (MvPolynomial (Fin n) k)}
    (hTH : IsSquarefreeRegularSystem T H) {u : Fin (freeVars T).card → ℝ}
    (hbp : aeval (extendFree T u) (borderPoly T H) ≠ 0) : SpecializesWell T H u := by
  classical
  let uℂ : Fin (freeVars T).card → ℂ := fun i ↦ (u i : ℂ)
  let φℝ := specializeFreeHom T u; let φℂ := specializeFreeHom T uℂ
  have hT_lt_ind : ∀ m : ℕ,
      (∀ s ∈ filterLt T m, ∀ w : Fin n, mainVar s = some w →
        mainVar (φℂ s) = some w ∧ degVar w (φℂ s) = degVar w s ∧ init (φℂ s) = φℂ (init s)) ∧
      IsSquarefreeChain ((filterLt T m).image φℂ) := by
    intro m; induction m with
    | zero =>
      have hempty : filterLt T 0 = ∅ := by ext s; simp [filterLt]
      simp [hempty]
    | succ m ih =>
      by_cases hex : ∃ t ∈ T, ∃ v₀ : Fin n, mainVar t = some v₀ ∧ v₀.1 = m
      · obtain ⟨t, htT, v₀, hv₀, hv₀m⟩ := hex
        exact specializesWell_complex_step hTH hbp ih htT hv₀ hv₀m
      · have hT_lt_eq : filterLt T (m + 1) = filterLt T m := by
          ext s; simp only [filterLt, Finset.mem_filter]
          refine and_congr_right fun hsT ↦ exists_congr fun w ↦ and_congr_right fun hsw ↦ ?_
          exact ⟨fun hwm ↦ (Nat.lt_succ_iff_lt_or_eq.mp hwm).resolve_right
            (fun heq ↦ hex ⟨s, hsT, w, hsw, heq⟩), Nat.lt_succ_of_lt⟩
        rw [hT_lt_eq]; exact ih
  have hT_lt_n : filterLt T n = T := by
    ext s; simp only [filterLt, Finset.mem_filter, and_iff_left_iff_imp]
    intro hsT
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((isTriangularSet_iff.mp hTH.isSquarefreeChain.isTriangularSet).1 s hsT)
    exact ⟨v, hv, v.2⟩
  obtain ⟨hT_pres_ℂ, hT_sq_ℂ⟩ := hT_lt_n ▸ hT_lt_ind n
  have hH_reg_ℂ : ∀ p ∈ H.image φℂ, IsRegularMod p (satIdeal (T.image φℂ)) := by
    intro p hp; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
    refine isRegularMod_of_forall_quasiComponent_ne_zero hT_sq_ℂ fun x hx h0 ↦ ?_
    exact aeval_extendFree_iteratedResultant_ne_zero u hbp hh
      (aeval_extendFree_iteratedResultant_eq_zero u (vars_iteratedResultant_subset_freeVars T h)
        h0 fun t ht ↦ (mem_quasiComponent_iff.mp hx).1 (φℂ t) (Finset.mem_image_of_mem _ ht))
  have himg : ∀ S : Finset (MvPolynomial (Fin n) k),
      (S.image φℝ).image (MvPolynomial.map Complex.ofRealHom) = S.image φℂ := fun S ↦ by
    ext q; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hq⟩ ↦ ⟨s, hs, hq ▸ (map_ofRealHom_specializeFreeHom T u s).symm⟩,
      fun ⟨s, hs, hq⟩ ↦ ⟨φℝ s, ⟨s, hs, rfl⟩, hq ▸ map_ofRealHom_specializeFreeHom T u s⟩⟩
  have hSRS_ℝ : IsSquarefreeRegularSystem (T.image φℝ) (H.image φℝ) :=
    isSquarefreeRegularSystem_of_image_map_ofRealHom
      (himg T ▸ himg H ▸ isSquarefreeRegularSystem_iff.mpr
        ⟨hT_sq_ℂ, isRegularSystem_iff.mpr ⟨hT_sq_ℂ.isRegularChain, hH_reg_ℂ⟩⟩)
  rw [specializesWell_iff]
  refine ⟨fun t ht v hv ↦ ?_, hSRS_ℝ⟩
  obtain ⟨hmℂ, hdℂ, _⟩ := hT_pres_ℂ t ht v hv
  rw [← map_ofRealHom_specializeFreeHom T u t, mainVar_map_of_injective ofRealHom_injective] at hmℂ
  rw [← map_ofRealHom_specializeFreeHom T u t, degVar_map_of_injective ofRealHom_injective] at hdℂ
  exact ⟨hmℂ, hdℂ⟩

end DescentAndSpecialization

end WellSpecialization

/-! ### 2. Regular Semi-Algebraic Systems (`RegularSAS`) and Concrete Witnesses -/

/-- A regular semi-algebraic system `[𝒬, T, P_>]` in `n` variables over `ℚ`. -/
@[ext]
structure RegularSAS (n : ℕ) : Type where
  /-- Squarefree regular chain of polynomial equations `t = 0`. -/
  chain : Finset (MvPolynomial (Fin n) ℚ)
  /-- Finite set of strict positivity constraints `p > 0`. -/
  ineqs : Finset (MvPolynomial (Fin n) ℚ)
  /-- Quantifier-free polynomial formula constraining the free variables of `chain`. -/
  formula : RealPolyFormula n ℚ
  /-- Witness that `(chain, ineqs)` is a squarefree regular system. -/
  isSquarefreeRegularSystem : IsSquarefreeRegularSystem chain ineqs
  /-- `formula` only uses variables in `freeVars chain`. -/
  formula_vars_subset : formula.varsSupportedOn (freeVars chain)
  /-- The projected free-parameter domain is nonempty. -/
  projSet_nonempty : (projFree chain '' formula.zeroSet ℝ).Nonempty
  /-- The projected free-parameter domain is open in `Fin (freeVars chain).card → ℝ`. -/
  isOpen_projSet : IsOpen (projFree chain '' formula.zeroSet ℝ)
  /-- Every parameter point in the projected domain specializes `(chain, ineqs)` well. -/
  specializesWell : ∀ u ∈ projFree chain '' formula.zeroSet ℝ, SpecializesWell chain ineqs u
  /-- Every parameter point in the projected domain lifts to at least one real fiber solution. -/
  fiber_solvable : ∀ u ∈ projFree chain '' formula.zeroSet ℝ,
    ∃ y : Fin (algVars chain).card → ℝ,
      (∀ t ∈ chain, aeval (combineVars chain u y) t = 0) ∧
      (∀ p ∈ ineqs, 0 < aeval (combineVars chain u y) p)

namespace RegularSAS

/-- The real zero set `Z_ℝ(𝒬, T, P_>)` of a regular semi-algebraic system `R`. -/
def zeroSet {n : ℕ} (R : RegularSAS n) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    x ∈ R.formula.zeroSet ℝ ∧ (∀ t ∈ R.chain, aeval x t = 0) ∧ (∀ p ∈ R.ineqs, 0 < aeval x p)}

/-- Definitional equation for `RegularSAS.zeroSet`. -/
theorem zeroSet_def {n : ℕ} (R : RegularSAS n) :
    R.zeroSet = {x : Fin n → ℝ |
      x ∈ R.formula.zeroSet ℝ ∧ (∀ t ∈ R.chain, aeval x t = 0) ∧
        (∀ p ∈ R.ineqs, 0 < aeval x p)} := by rfl

@[grind =]
theorem mem_zeroSet_iff {n : ℕ} (R : RegularSAS n) (x : Fin n → ℝ) :
    x ∈ R.zeroSet ↔
      x ∈ R.formula.zeroSet ℝ ∧ (∀ t ∈ R.chain, aeval x t = 0) ∧
        (∀ p ∈ R.ineqs, 0 < aeval x p) := Iff.rfl

/-- Every regular semi-algebraic system has a nonempty real zero set. -/
theorem nonempty_zeroSet {n : ℕ} (R : RegularSAS n) : R.zeroSet.Nonempty := by
  obtain ⟨u, hu⟩ := R.projSet_nonempty; obtain ⟨x₀, hx₀, rfl⟩ := hu
  obtain ⟨y, hyc, hyi⟩ := R.fiber_solvable (projFree R.chain x₀) ⟨x₀, hx₀, rfl⟩
  let x := combineVars R.chain (projFree R.chain x₀) y
  have heqOn : Set.EqOn x x₀ (freeVars R.chain) := fun v hv ↦ by
    obtain ⟨i, rfl⟩ := exists_freeEmb_eq_of_mem_freeVars hv; simp [x]
  have hx_f : x ∈ R.formula.zeroSet ℝ := by
    rw [RealPolyFormula.mem_zeroSet_iff,
      RealPolyFormula.eval_iff_of_eqOn R.formula_vars_subset heqOn]
    exact (RealPolyFormula.mem_zeroSet_iff ℝ R.formula x₀).mp hx₀
  exact ⟨x, (mem_zeroSet_iff R x).mpr ⟨hx_f, hyc, hyi⟩⟩

/-- Every regular semi-algebraic system defines a `TauCeti.IsSemialgebraic` subset of
`Fin n → ℝ`. -/
theorem isSemialgebraic_zeroSet {n : ℕ} (R : RegularSAS n) : TauCeti.IsSemialgebraic R.zeroSet := by
  let P : SemialgebraicPresentation n ℚ :=
    { eqs := R.chain, nonneg := ∅, pos := R.ineqs, neq := ∅ }
  have hEq : R.zeroSet = R.formula.zeroSet ℝ ∩ P.zeroSet ℝ := by
    ext x
    simp only [mem_zeroSet_iff, Set.mem_inter_iff, SemialgebraicPresentation.mem_zeroSet_iff, P,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, and_true]
  rw [hEq]; exact R.formula.isSemialgebraic_zeroSet.inter P.isSemialgebraic_zeroSet

end RegularSAS

section Witnesses

/-- Concrete `d = 0` singleton witness for `RegularSAS 2`: `{X 0 - 1, X 1 - 2}` with inequality
`X 0 > 0` and empty free-variable set (`(freeVars chain).card = 0`). -/
noncomputable def regularSASSingletonWitness : RegularSAS 2 := by
  classical
  let p₀ : MvPolynomial (Fin 2) ℚ := X 0 - 1
  let p₁ : MvPolynomial (Fin 2) ℚ := X 1 - 2
  let T : Finset (MvPolynomial (Fin 2) ℚ) := {p₀, p₁}
  let H : Finset (MvPolynomial (Fin 2) ℚ) := {X 0}
  have h2 : (2 : MvPolynomial (Fin 2) ℚ) = C 2 := (map_ofNat C 2).symm
  have hp₀_mi : mainVar p₀ = some 0 ∧ init p₀ = 1 := by
    simpa [p₀] using mainVar_and_init_mul_X_pow_sub_C (n := 2) (v := 0)
      (c := (1 : MvPolynomial (Fin 2) ℚ)) one_ne_zero (fun _ h ↦ by simp at h) le_rfl 1
  have hp₁_mi : mainVar p₁ = some 1 ∧ init p₁ = 1 := by
    simpa [p₁, h2] using mainVar_and_init_mul_X_pow_sub_C (n := 2) (v := 1)
      (c := (1 : MvPolynomial (Fin 2) ℚ)) one_ne_zero (fun _ h ↦ by simp at h) le_rfl 2
  have hrc₀ : IsRegularChain ({p₀} : Finset (MvPolynomial (Fin 2) ℚ)) := by
    simpa using isRegularChain_empty.insert_gt hp₀_mi.1
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by rw [hp₀_mi.2, satIdeal_empty, isRegularMod_one_iff]; exact bot_ne_top)
  have hrc : IsRegularChain T := by
    have hgt : ∀ s ∈ ({p₀} : Finset (MvPolynomial (Fin 2) ℚ)), ∀ w : Fin 2,
        mainVar s = some w → w < 1 := fun s hs w hsw ↦ by
      rw [Finset.mem_singleton.mp hs, hp₀_mi.1] at hsw; rw [← Option.some.inj hsw]; decide
    have h1 := hrc₀.insert_gt hp₁_mi.1 hgt
      (by rw [hp₁_mi.2, isRegularMod_one_iff]; exact hrc₀.satIdeal_ne_top)
    rwa [Finset.pair_comm] at h1
  have hsq : IsSquarefreeChain T := by
    refine isSquarefreeChain_iff.mpr ⟨hrc, fun t ht ↦ ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht1
    · rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hp₀_mi.1,
        show pderiv 0 p₀ = 1 from by rw [show p₀ = X 0 - C 1 by rfl]; simp, isRegularMod_one_iff]
      exact hrc.satIdeal_ne_top
    · rw [Finset.mem_singleton.mp ht1, mainDeriv_eq_pderiv_of_mainVar_eq_some hp₁_mi.1,
        show pderiv 1 p₁ = 1 from by rw [show p₁ = X 1 - C 2 by rw [← h2] ]; simp,
        isRegularMod_one_iff]
      exact hrc.satIdeal_ne_top
  have hsys : IsSquarefreeRegularSystem T H := by
    refine isSquarefreeRegularSystem_iff.mpr ⟨hsq, isRegularSystem_iff.mpr ⟨hrc, fun p hp ↦ ?_⟩⟩
    rw [Finset.mem_singleton.mp hp]
    refine isRegularMod_of_mul_sub_one_mem hrc.satIdeal_ne_top (s := 1) ?_
    rw [mul_one]; exact span_le_satIdeal T (Ideal.subset_span (Finset.mem_insert_self p₀ {p₁}))
  have halg : algVars T = Finset.univ := by
    ext v; simp only [mem_algVars_iff, Finset.mem_univ, iff_true, T, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases v
    · exact ⟨p₀, Or.inl rfl, hp₀_mi.1⟩
    · exact ⟨p₁, Or.inr rfl, hp₁_mi.1⟩
  have hfree : freeVars T = ∅ := by rw [freeVars_def, halg, Finset.sdiff_self]
  have hcard0 : (freeVars T).card = 0 := by rw [hfree, Finset.card_empty]
  have hproj_univ : projFree T '' (RealPolyFormula.top : RealPolyFormula 2 ℚ).zeroSet ℝ =
      Set.univ := by
    ext u; simp only [RealPolyFormula.zeroSet_top, Set.image_univ, Set.mem_range, Set.mem_univ,
      iff_true]
    exact ⟨0, funext fun i ↦ Fin.elim0 (hcard0 ▸ i)⟩
  refine
    { chain := T, ineqs := H, formula := RealPolyFormula.top, isSquarefreeRegularSystem := hsys,
      formula_vars_subset := by simp [RealPolyFormula.top_def],
      projSet_nonempty := by rw [hproj_univ]; exact Set.univ_nonempty,
      isOpen_projSet := by rw [hproj_univ]; exact isOpen_univ,
      specializesWell := fun u _ ↦ ?_, fiber_solvable := fun u _ ↦ ?_ }
  · refine IsSquarefreeRegularSystem.specializesWell_of_borderPoly_ne_zero hsys ?_
    have hbp_vars : (borderPoly T H).vars = ∅ :=
      Finset.subset_empty.mp
        (hfree ▸ IsSquarefreeRegularSystem.vars_borderPoly_subset_freeVars hsys)
    rw [vars_eq_empty_iff_eq_C.mp hbp_vars, aeval_C]
    intro hC0; have hne := IsSquarefreeRegularSystem.borderPoly_ne_zero hsys
    rw [vars_eq_empty_iff_eq_C.mp hbp_vars] at hne
    exact hne (by
      rw [show (borderPoly T H).coeff 0 = 0 from (algebraMap ℚ ℝ).injective (by simpa using hC0),
        map_zero])
  · let x : Fin 2 → ℝ := ![1, 2]
    have hu_eq : u = projFree T x := funext fun i ↦ Fin.elim0 (hcard0 ▸ i)
    refine ⟨projAlg T x, fun t ht ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hu_eq, combineVars_projFree_projAlg]
      rcases Finset.mem_insert.mp ht with rfl | ht1
      · simp [p₀, x]
      · rw [Finset.mem_singleton.mp ht1]; simp [p₁, x]
    · rw [hu_eq, combineVars_projFree_projAlg, Finset.mem_singleton.mp hp]; simp [x]

/-- Concrete open-hyperbola witness for `RegularSAS 2`: `X 0 * X 1 - 1 = 0` over `X 0 > 0`. -/
noncomputable def regularSASHyperbolaWitness : RegularSAS 2 := by
  classical
  let p : MvPolynomial (Fin 2) ℚ := X 0 * X 1 - 1
  let T : Finset (MvPolynomial (Fin 2) ℚ) := {p}
  let φ : RealPolyFormula 2 ℚ := .pos (X 0)
  have hp_mi : mainVar p = some 1 ∧ init p = X 0 := by
    simpa [p] using mainVar_and_init_mul_X_pow_sub_C (n := 2) (v := 1)
      (c := (X 0 : MvPolynomial (Fin 2) ℚ)) (X_ne_zero 0)
      (fun j hj ↦ by simp only [vars_X, Finset.mem_singleton] at hj; rw [hj]; decide) le_rfl 1
  have hrc : IsRegularChain T := by
    have h0 : IsRegularMod (init p) (satIdeal (∅ : Finset (MvPolynomial (Fin 2) ℚ))) := by
      rw [hp_mi.2, satIdeal_empty]
      exact isRegularMod_iff.mpr ⟨X_ne_zero 0, fun q hq ↦ by
        simp only [Ideal.mem_bot, mul_eq_zero] at hq ⊢; exact hq.resolve_left (X_ne_zero 0)⟩
    simpa [T] using isRegularChain_empty.insert_gt hp_mi.1
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) h0
  have hsq : IsSquarefreeChain T := by
    refine isSquarefreeChain_iff.mpr ⟨hrc, fun t ht ↦ ?_⟩
    rw [Finset.mem_singleton.mp ht, mainDeriv_eq_pderiv_of_mainVar_eq_some hp_mi.1,
      show pderiv 1 p = X 0 from by rw [show p = X 0 * X 1 - C 1 by rfl]; simp, ← hp_mi.2]
    exact isRegularMod_init_of_mem_satIdeal hrc.satIdeal_ne_top (Finset.mem_singleton_self p)
  have hsys : IsSquarefreeRegularSystem T ∅ := (isSquarefreeRegularSystem_empty_right T).mpr hsq
  have halg : algVars T = {1} := by
    ext v; simp only [mem_algVars_iff, T, Finset.mem_singleton]
    exact ⟨fun ⟨_, rfl, hm⟩ ↦ Option.some.inj (hm.symm.trans hp_mi.1),
      fun hv ↦ ⟨p, rfl, hv ▸ hp_mi.1⟩⟩
  have hfree : freeVars T = {0} := by
    ext v; simp only [mem_freeVars_iff, halg, Finset.mem_singleton]; fin_cases v <;> decide
  have hcard1 : (freeVars T).card = 1 := by rw [hfree, Finset.card_singleton]
  let idx0 : Fin (freeVars T).card := ⟨0, hcard1 ▸ Nat.zero_lt_one⟩
  have hfreeEmb0 : freeEmb T idx0 = 0 :=
    Finset.mem_singleton.mp (hfree ▸ freeEmb_mem_freeVars T idx0)
  have hproj_eq : projFree T '' φ.zeroSet ℝ = {u : Fin (freeVars T).card → ℝ | 0 < u idx0} := by
    ext u; simp only [φ, RealPolyFormula.zeroSet_pos, Set.mem_image, Set.mem_ofPred_eq, aeval_X]
    refine ⟨fun ⟨x, hx, hxu⟩ ↦ ?_, fun hu ↦ ⟨extendFree T u, ?_, projFree_extendFree T u⟩⟩
    · rw [← hxu, projFree_apply, hfreeEmb0]; exact hx
    · simpa [extendFree_def, ← hfreeEmb0] using hu
  refine
    { chain := T, ineqs := ∅, formula := φ, isSquarefreeRegularSystem := hsys,
      formula_vars_subset := by simp [φ, hfree],
      projSet_nonempty := by rw [hproj_eq]; exact ⟨fun _ ↦ 1, show (0 : ℝ) < 1 from zero_lt_one⟩,
      isOpen_projSet := by rw [hproj_eq]; exact isOpen_Ioi.preimage (continuous_apply idx0),
      specializesWell := fun u hu ↦ ?_, fiber_solvable := fun u hu ↦ ?_ }
  · rw [hproj_eq, Set.mem_ofPred_eq] at hu
    refine IsSquarefreeRegularSystem.specializesWell_of_borderPoly_ne_zero hsys ?_
    rw [aeval_borderPoly_ne_zero_iff_borderProd]
    have hpd : mainDeriv p = X 0 := by
      rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hp_mi.1, show p = X 0 * X 1 - C 1 by rfl]; simp
    have hdeg1 : degVar 1 p = 1 := by
      rw [degVar_def, show p = X 0 * X 1 - C 1 by rfl, map_sub, map_mul,
        splitVarEquiv_X_ne _ 1 (by decide), splitVarEquiv_X_self, splitVarEquiv_C,
        sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C,
        Polynomial.natDegree_C_mul_X _ (X_ne_zero _)]
    have hres : iteratedResultant (mainDeriv p) T = X 0 := by
      dsimp only [T]
      rw [iteratedResultant_eq_of_max _ hrc.isTriangularSet (Finset.mem_singleton_self p)
        hp_mi.1 (fun t ht w htw ↦ by
          rw [Finset.mem_singleton.mp ht, hp_mi.1] at htw
          exact le_of_eq (Option.some.inj htw).symm),
        Finset.erase_singleton, iteratedResultant_empty, hpd,
        varResultant_eq_pow_of_notMem_vars (by simp), hdeg1, pow_one]
    rw [borderProd_def, Finset.prod_empty, mul_one]; dsimp only [T]
    rw [Finset.prod_singleton, hres, aeval_X, ← hfreeEmb0, extendFree_def, combineVars_freeEmb]
    exact hu.ne'
  · rw [hproj_eq, Set.mem_ofPred_eq] at hu
    let x : Fin 2 → ℝ := ![u idx0, (u idx0)⁻¹]
    have hu_eq : u = projFree T x := by
      ext i; obtain rfl : i = idx0 := Fin.ext (by have := i.2; omega)
      simp [projFree_apply, hfreeEmb0, x]
    refine ⟨projAlg T x, fun t ht ↦ ?_, fun q hq ↦ absurd hq (Finset.notMem_empty _)⟩
    rw [hu_eq, combineVars_projFree_projAlg, Finset.mem_singleton.mp ht]
    simp only [p, map_sub, map_mul, aeval_X, map_one, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_inv_cancel₀ hu.ne', sub_self]

/-- Real zero set of `regularSASSingletonWitness`: the singleton `{(1, 2)}`. -/
@[simp, grind =]
theorem regularSASSingletonWitness_zeroSet :
    regularSASSingletonWitness.zeroSet = {![(1 : ℝ), (2 : ℝ)]} := by
  classical
  ext x
  simp only [RegularSAS.mem_zeroSet_iff, regularSASSingletonWitness,
    RealPolyFormula.mem_zeroSet_iff, RealPolyFormula.eval_top, Finset.mem_insert,
    Finset.mem_singleton, true_and, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, -⟩
    have h0 : aeval (R := ℚ) x (X 0 - 1) = (0 : ℝ) := hc _ (Or.inl rfl)
    have h1 : aeval (R := ℚ) x (X 1 - 2) = (0 : ℝ) := hc _ (Or.inr rfl)
    simp only [map_sub, aeval_X, map_one, map_ofNat, sub_eq_zero] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rintro t (rfl | rfl) <;> simp
    · intro p hp; rw [hp]; simp

/-- Real zero set of `regularSASHyperbolaWitness`: the positive open hyperbola branch
`x₀ * x₁ - 1 = 0 ∧ x₀ > 0`. -/
@[simp, grind =]
theorem regularSASHyperbolaWitness_zeroSet :
    regularSASHyperbolaWitness.zeroSet =
      {x : Fin 2 → ℝ |
        aeval (R := ℚ) x (X 0 * X 1 - 1) = (0 : ℝ) ∧ (0 : ℝ) < aeval (R := ℚ) x (X 0)} := by
  ext x
  simp only [RegularSAS.mem_zeroSet_iff, regularSASHyperbolaWitness,
    RealPolyFormula.mem_zeroSet_iff, RealPolyFormula.eval_pos, Finset.mem_singleton,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, forall_eq,
    Set.mem_ofPred_eq]
  tauto

end Witnesses

end PaperLib.MvPolynomial

end
