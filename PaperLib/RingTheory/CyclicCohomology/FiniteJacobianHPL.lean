module

public import PaperLib.RingTheory.CyclicCohomology.BarTransferHPL
public import PaperLib.RingTheory.PowerSeries.OperatorLift
public import TauCeti.Algebra.Homology.Contraction.Perturbation.Filtered

import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel

/-!
# Finite-Jacobian Downward-Splitting Contraction and `u`-Adic HPL

This module develops the finite-Jacobian downward-splitting contraction and `u`-adic homological
perturbation lemma (`thm:v5-HPL-GM`) on top of `TauCeti.LinearSpecialContraction`,
`TauCeti.LinearContraction.normalize`, `TauCeti.LinearSpecialContraction.perturb`,
`TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isCompleteFiltration`,
and `PowerSeries.liftLinear`:

1. **Bounded Exact-Below-Top Projective Complex Contraction**
   (`boundedComplexTotalDiff`, `boundedComplexTopContractionOfSplit`,
   `exists_downwardSplitting_of_projective`, `boundedComplexTopContraction`):
   for any finite complex `Ω 0 → ⋯ → Ω n` of projective `R`-modules exact in degrees `< n`
   with projective top cohomology `J = Ω n / im d_{n-1}`, constructs by downward induction an
   exact `R`-linear `LinearSpecialContraction` onto `(J, 0)`.
2. **Complete `u`-Adic Filtration and `u`-Adic HPL Perturbation**
   (`powerSeriesFiltration`, `isCompleteFiltration_powerSeriesFiltration`,
   `LinearSpecialContraction.liftPowerSeries`, `uShiftLift`,
   `isUnit_one_add_uShiftLift_mul_homotopy`, `uAdicPerturbedContraction`,
   `uAdicPerturbedContraction_incl_eq_of_comp_incl_eq_zero`,
   `uAdicPerturbedDiff_eq_zero_of_comp_incl_eq_zero`, `uAdicPerturbedHomologyEquiv`):
   lifts the contraction coefficientwise to `Ω⟦u⟧ → J⟦u⟧`, proves that `u • d_dR` strictly raises
   the complete `u`-adic filtration, applies HPL to obtain the perturbed special contraction of
   `(Ω⟦u⟧, d₀ + u • d_dR)` onto `(J⟦u⟧, d')`, shows `d' = 0` and `i' = i` whenever `d_dR ∘ i = 0`,
   and induces the canonical isomorphism `H(Ω⟦u⟧, d₀ + u • d_dR) ≃ₗ[R₀] J⟦u⟧`.
3. **`u`-Scaled Transferred Gauss–Manin Connection**
   (`uScaledTransferredConn`, `uScaledTransferredConn_coeff_zero`,
   `uScaledTransferredConn_leibniz`):
   transfers the `u`-scaled connection `u • ∂_t + μ` to `N⟦u⟧` via `p' ∘ (u • ∂_t + μ) ∘ i'`,
   proving that it preserves `N⟦u⟧` (hence the connection matrix lies in `u⁻¹ R₀⟦u⟧` with at most
   a simple pole at `u = 0`), satisfies the `u`-scaled Leibniz rule, and has exact leading residue
   `p ∘ μ ∘ i` at `u = 0`.

## Main declarations

* `TauCeti.boundedComplexTotalDiff`, `TauCeti.boundedComplexTopContractionOfSplit`,
  `TauCeti.exists_downwardSplitting_of_projective`, `TauCeti.boundedComplexTopContraction`.
* `TauCeti.powerSeriesFiltration`, `TauCeti.isCompleteFiltration_powerSeriesFiltration`,
  `TauCeti.LinearSpecialContraction.liftPowerSeries`, `TauCeti.uShiftLift`,
  `TauCeti.isUnit_one_add_uShiftLift_mul_homotopy`, `TauCeti.uAdicPerturbedContraction`,
  `TauCeti.uAdicPerturbedContraction_incl_eq_of_comp_incl_eq_zero`,
  `TauCeti.uAdicPerturbedDiff_eq_zero_of_comp_incl_eq_zero`,
  `TauCeti.uAdicPerturbedHomologyEquiv`.
* `TauCeti.uScaledTransferredConn`, `TauCeti.uScaledTransferredConn_coeff_zero`,
  `TauCeti.uScaledTransferredConn_leibniz`.
* Positive and negative `[Nontrivial]` witnesses:
  `TauCeti.exists_nontrivial_uAdicPerturbedContraction_witness`,
  `TauCeti.uAdicPerturbedDiff_nonzero_counterexample`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators PowerSeries

namespace TauCeti

/-! ### 1. Bounded Projective Complex Downward-Splitting Contraction -/

section BoundedTopContraction

variable {R : Type*} [Ring R]

/-- Total differential `d₀` on the finite direct sum `∀ k : Fin (n + 1), Ω k.1`, sending degree
`k < n` via `d k : Ω k →ₗ[R] Ω (k + 1)` and degree `n` to `0`. -/
def boundedComplexTotalDiff {n : ℕ} {Ω : ℕ → Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1)) :
    Module.End R (∀ k : Fin (n + 1), Ω k.1) where
  toFun x k :=
    match k with
    | ⟨0, _⟩ => 0
    | ⟨j + 1, hj⟩ => d j (Nat.lt_of_succ_lt_succ hj) (x ⟨j, by omega⟩)
  map_add' x y := by
    funext ⟨k, hk⟩
    cases k with
    | zero => exact (add_zero (0 : Ω 0)).symm
    | succ j => exact map_add (d j (Nat.lt_of_succ_lt_succ hk)) _ _
  map_smul' r x := by
    funext ⟨k, hk⟩
    cases k with
    | zero => exact (smul_zero r).symm
    | succ j => exact map_smul (d j (Nat.lt_of_succ_lt_succ hk)) _ _

theorem boundedComplexTotalDiff_zero {n : ℕ} {Ω : ℕ → Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
    (x : ∀ k : Fin (n + 1), Ω k.1) :
    boundedComplexTotalDiff d x ⟨0, Nat.zero_lt_succ n⟩ = 0 := rfl

@[simp]
theorem boundedComplexTotalDiff_succ {n : ℕ} {Ω : ℕ → Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
    (x : ∀ k : Fin (n + 1), Ω k.1) (j : ℕ) (hj : j + 1 < n + 1) :
    boundedComplexTotalDiff d x ⟨j + 1, hj⟩ =
      d j (Nat.lt_of_succ_lt_succ hj) (x ⟨j, by omega⟩) := rfl

/-- If consecutive differentials compose to zero, the total differential squares to zero. -/
theorem boundedComplexTotalDiff_sq {n : ℕ} {Ω : ℕ → Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
    (hd : ∀ (j : ℕ) (hj : j + 1 < n), d (j + 1) hj ∘ₗ d j (by omega) = 0) :
    boundedComplexTotalDiff d ∘ₗ boundedComplexTotalDiff d = 0 := by
  refine LinearMap.ext fun x ↦ funext fun ⟨k, hk⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  cases k with
  | zero => rfl
  | succ j =>
    cases j with
    | zero =>
      rw [boundedComplexTotalDiff_succ, boundedComplexTotalDiff_zero, map_zero]
    | succ i =>
      rw [boundedComplexTotalDiff_succ, boundedComplexTotalDiff_succ]
      exact LinearMap.congr_fun (hd i (Nat.lt_of_succ_lt_succ hk)) _

/-- Given a downward-splitting family of homotopies `h : ∀ k < n, Ω (k + 1) →ₗ[R] Ω k`
for a bounded complex `Ω 0 → ⋯ → Ω n` with top cohomology `J`, constructs the normalized
`LinearSpecialContraction` of `(∀ k : Fin (n + 1), Ω k.1, d₀)` onto `(J, 0)`. -/
def boundedComplexTopContractionOfSplit {n : ℕ} {Ω : ℕ → Type*} {J : Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)]
    [AddCommGroup J] [Module R J]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
    (hd : ∀ (j : ℕ) (hj : j + 1 < n), d (j + 1) hj ∘ₗ d j (by omega) = 0)
    (σTop : J →ₗ[R] Ω n)
    (πTop : Ω n →ₗ[R] J)
    (hπσ : πTop ∘ₗ σTop = LinearMap.id)
    (hπd : ∀ (hn : 0 < n),
      πTop ∘ₗ (Nat.sub_add_cancel hn ▸ d (n - 1) (by omega) : Ω (n - 1) →ₗ[R] Ω n) = 0)
    (h : ∀ k : ℕ, k < n → Ω (k + 1) →ₗ[R] Ω k)
    (hZero : ∀ (hn : 0 < n), h 0 hn ∘ₗ d 0 hn = LinearMap.id)
    (hMid : ∀ (j : ℕ) (hj : j + 1 < n),
      d j (by omega) ∘ₗ h j (by omega) + h (j + 1) hj ∘ₗ d (j + 1) hj = LinearMap.id)
    (hTop : ∀ (hn : 0 < n) (x : Ω n),
      (Nat.sub_add_cancel hn ▸ d (n - 1) (by omega)
        (h (n - 1) (by omega) (Nat.sub_add_cancel hn |>.symm ▸ x)) : Ω n) =
      x - σTop (πTop x))
    (hZeroTop : n = 0 → σTop ∘ₗ πTop = LinearMap.id) :
    LinearSpecialContraction (boundedComplexTotalDiff d) (0 : Module.End R J) := by
  let inclRaw : J →ₗ[R] (∀ k : Fin (n + 1), Ω k.1) :=
    { toFun := fun y k ↦ if hk : k.1 = n then hk.symm ▸ σTop y else 0
      map_add' := fun y₁ y₂ ↦ by
        funext ⟨k, hk⟩
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [hkn]
      map_smul' := fun r y ↦ by
        funext ⟨k, hk⟩
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [hkn] }
  let projRaw : (∀ k : Fin (n + 1), Ω k.1) →ₗ[R] J :=
    { toFun := fun x ↦ πTop (x ⟨n, Nat.lt_succ_self n⟩)
      map_add' := fun x y ↦ map_add πTop _ _
      map_smul' := fun r x ↦ map_smul πTop _ _ }
  let hRaw : Module.End R (∀ k : Fin (n + 1), Ω k.1) :=
    { toFun := fun x k ↦
        if hk : k.1 < n then h k.1 hk (x ⟨k.1 + 1, by omega⟩) else 0
      map_add' := fun x y ↦ by
        funext k; by_cases hk : k.1 < n <;> simp [hk]
      map_smul' := fun r x ↦ by
        funext k; by_cases hk : k.1 < n <;> simp [hk] }
  refine ({ incl := inclRaw
            proj := projRaw
            homotopy := hRaw
            dM_comp_incl := ?_
            proj_comp_dM := ?_
            proj_comp_incl := ?_
            dM_comp_homotopy_add_homotopy_comp_dM := ?_ } :
            LinearContraction (boundedComplexTotalDiff d) (0 : Module.End R J)).normalize
    (boundedComplexTotalDiff_sq d hd)
  · refine LinearMap.ext fun y ↦ funext fun ⟨k, hk⟩ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    cases k with
    | zero => rfl
    | succ j =>
      rw [boundedComplexTotalDiff_succ]
      have hne : j ≠ n := by omega
      simp [inclRaw, hne]
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, projRaw, LinearMap.coe_mk, AddHom.coe_mk]
    cases n with
    | zero =>
      rw [boundedComplexTotalDiff_zero, map_zero]
    | succ m =>
      rw [boundedComplexTotalDiff_succ]
      have h1 := LinearMap.congr_fun (hπd (Nat.succ_pos m)) (x ⟨m, by omega⟩)
      simpa using h1
  · refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, projRaw, inclRaw, LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceDIte]
    exact LinearMap.congr_fun hπσ y
  · refine LinearMap.ext fun x ↦ funext fun ⟨k, hk⟩ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Pi.add_apply, Pi.sub_apply]
    cases n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hz := LinearMap.congr_fun (hZeroTop rfl) (x ⟨0, Nat.zero_lt_one⟩)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hz
      rw [boundedComplexTotalDiff_zero, zero_add]
      simp only [hRaw, inclRaw, projRaw, LinearMap.coe_mk, AddHom.coe_mk, Nat.not_lt_zero,
        ↓reduceDIte, hz, sub_self]
    | succ m =>
      cases k with
      | zero =>
        have h0 := LinearMap.congr_fun (hZero (Nat.succ_pos m)) (x ⟨0, Nat.zero_lt_succ _⟩)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0
        rw [boundedComplexTotalDiff_zero, zero_add]
        simp only [hRaw, inclRaw, LinearMap.coe_mk, AddHom.coe_mk, Nat.succ_pos, ↓reduceDIte,
          Nat.zero_ne_add_one, sub_zero]
        exact h0
      | succ j =>
        by_cases hj : j < m
        · have hm := LinearMap.congr_fun (hMid j (by omega)) (x ⟨j + 1, hk⟩)
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hm
          rw [boundedComplexTotalDiff_succ]
          simp only [hRaw, inclRaw, LinearMap.coe_mk, AddHom.coe_mk, show j < m + 1 by omega,
            show j + 1 < m + 1 by omega, show j + 1 ≠ m + 1 by omega, ↓reduceDIte, sub_zero]
          exact hm
        · have hjm : j = m := by omega
          subst hjm
          have htop := hTop (Nat.succ_pos j) (x ⟨j + 1, hk⟩)
          rw [boundedComplexTotalDiff_succ]
          simp only [hRaw, inclRaw, projRaw, LinearMap.coe_mk, AddHom.coe_mk, Nat.lt_succ_self,
            lt_self_iff_false, ↓reduceDIte, add_zero]
          simpa using htop

end BoundedTopContraction

section BoundedTopContractionAux

/-- Downward inductive splitting of a bounded exact-below-top complex of projective `R`-modules
with projective top cohomology `J = Ω n / im d_{n-1}`. -/
private theorem exists_downwardSplitting_of_projective_aux.{uR, uM}
    {R : Type uR} [Ring R] :
    ∀ {n : ℕ} {Ω : ℕ → Type uM} {J : Type uM}
      [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)] [∀ k, Module.Projective R (Ω k)]
      [AddCommGroup J] [Module R J] [Module.Projective R J]
      (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
      (πTop : Ω n →ₗ[R] J)
      (_hπSurj : Function.Surjective πTop)
      (_hπKer : ∀ (hn : 0 < n),
        LinearMap.ker πTop =
          LinearMap.range ((Nat.sub_add_cancel hn ▸ d (n - 1) (by omega) :
            Ω (n - 1) →ₗ[R] Ω n)))
      (_hZeroKer : n = 0 → LinearMap.ker πTop = ⊥)
      (_hInj0 : ∀ (hn : 0 < n), Function.Injective (d 0 hn))
      (_hExact : ∀ (j : ℕ) (hj : j + 1 < n),
        LinearMap.ker (d (j + 1) hj) = LinearMap.range (d j (by omega))),
      ∃ (σTop : J →ₗ[R] Ω n) (h : ∀ k : ℕ, k < n → Ω (k + 1) →ₗ[R] Ω k),
        πTop ∘ₗ σTop = LinearMap.id ∧
        (∀ (hn : 0 < n), h 0 hn ∘ₗ d 0 hn = LinearMap.id) ∧
        (∀ (j : ℕ) (hj : j + 1 < n),
          d j (by omega) ∘ₗ h j (by omega) + h (j + 1) hj ∘ₗ d (j + 1) hj = LinearMap.id) ∧
        (∀ (hn : 0 < n) (x : Ω n),
          (Nat.sub_add_cancel hn ▸ d (n - 1) (by omega)
            (h (n - 1) (by omega) (Nat.sub_add_cancel hn |>.symm ▸ x)) : Ω n) =
          x - σTop (πTop x)) ∧
        (n = 0 → σTop ∘ₗ πTop = LinearMap.id)
  | 0, Ω, J, _, _, _, _, _, _, d, πTop, hπSurj, _, hZeroKer, _, _ => by
    obtain ⟨σTop, hπσ⟩ := Module.projective_lifting_property πTop LinearMap.id hπSurj
    refine ⟨σTop, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), hπσ,
      fun hn ↦ absurd hn (Nat.lt_irrefl 0), fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun hn ↦ absurd hn (Nat.lt_irrefl 0), fun _ ↦ ?_⟩
    refine LinearMap.ext fun x ↦ ?_
    have hmem : x - σTop (πTop x) ∈ LinearMap.ker πTop := by
      simp only [LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hπσ (πTop x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self]
    rw [hZeroKer rfl, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem.symm
  | m + 1, Ω, J, _, _, _, _, _, _, d, πTop, hπSurj, hπKer, _, hInj0, hExact => by
    obtain ⟨σTop, hπσ⟩ := Module.projective_lifting_property πTop LinearMap.id hπSurj
    have hkerTop : LinearMap.ker πTop = LinearMap.range (d m (Nat.lt_succ_self m)) := by
      simpa using hπKer (Nat.succ_pos m)
    have hmem_top (x : Ω (m + 1)) :
        x - σTop (πTop x) ∈ LinearMap.range (d m (Nat.lt_succ_self m)) := by
      rw [← hkerTop, LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hπσ (πTop x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self]
    let pTop : Ω (m + 1) →ₗ[R] LinearMap.range (d m (Nat.lt_succ_self m)) :=
      (LinearMap.id - σTop ∘ₗ πTop).codRestrict _ hmem_top
    have hpTop_id : ∀ z : LinearMap.range (d m (Nat.lt_succ_self m)), pTop z.1 = z := by
      intro z
      apply Subtype.ext
      change z.1 - σTop (πTop z.1) = z.1
      have hker : z.1 ∈ LinearMap.ker πTop := by rw [hkerTop]; exact z.2
      rw [LinearMap.mem_ker.mp hker, map_zero, sub_zero]
    have : Module.Projective R (LinearMap.range (d m (Nat.lt_succ_self m))) :=
      Module.Projective.of_split (LinearMap.range (d m (Nat.lt_succ_self m))).subtype pTop
        (LinearMap.ext hpTop_id)
    let d' : ∀ k : ℕ, k < m → Ω k →ₗ[R] Ω (k + 1) :=
      fun k hk ↦ d k (Nat.lt_succ_of_lt hk)
    let π' : Ω m →ₗ[R] LinearMap.range (d m (Nat.lt_succ_self m)) :=
      (d m (Nat.lt_succ_self m)).rangeRestrict
    have hπ'Surj : Function.Surjective π' := LinearMap.surjective_rangeRestrict _
    have hπ'Ker : ∀ (hm : 0 < m),
        LinearMap.ker π' =
          LinearMap.range ((Nat.sub_add_cancel hm ▸ d' (m - 1) (by omega) :
            Ω (m - 1) →ₗ[R] Ω m)) := by
      intro hm
      rw [LinearMap.ker_rangeRestrict]
      cases m with
      | zero => exact absurd hm (Nat.lt_irrefl 0)
      | succ m' =>
        simpa [d'] using hExact m' (Nat.lt_succ_self (m' + 1))
    have hZeroKer' : m = 0 → LinearMap.ker π' = ⊥ := by
      intro hm
      subst hm
      rw [LinearMap.ker_rangeRestrict]
      exact LinearMap.ker_eq_bot.mpr (hInj0 (Nat.zero_lt_one))
    have hInj0' : ∀ (hm : 0 < m), Function.Injective (d' 0 hm) :=
      fun _ ↦ hInj0 (Nat.succ_pos m)
    have hExact' : ∀ (j : ℕ) (hj : j + 1 < m),
        LinearMap.ker (d' (j + 1) hj) = LinearMap.range (d' j (by omega)) :=
      fun j hj ↦ hExact j (Nat.lt_succ_of_lt hj)
    obtain ⟨sLast, hPrev, hπsLast, hZero', hMid', hTop', hZeroTop'⟩ :=
      exists_downwardSplitting_of_projective_aux d' π' hπ'Surj hπ'Ker hZeroKer' hInj0' hExact'
    let hLast : Ω (m + 1) →ₗ[R] Ω m := sLast ∘ₗ pTop
    let hFull : ∀ k : ℕ, k < m + 1 → Ω (k + 1) →ₗ[R] Ω k :=
      fun k hk ↦ if hkm : k < m then hPrev k hkm else (show k = m by omega) ▸ hLast
    refine ⟨σTop, hFull, hπσ, ?_, ?_, ?_, fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)⟩
    · intro _
      cases m with
      | zero =>
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hFull, Nat.not_lt_zero, ↓reduceDIte]
        change sLast (pTop (d 0 (Nat.zero_lt_one) x)) = x
        have hp : pTop (d 0 (Nat.zero_lt_one) x) = π' x := hpTop_id (π' x)
        rw [hp]
        exact LinearMap.congr_fun (hZeroTop' rfl) x
      | succ m' =>
        simp only [hFull, Nat.succ_pos, ↓reduceDIte]
        exact hZero' (Nat.succ_pos m')
    · intro j hj
      by_cases hjm : j + 1 < m
      · have h1 : j < m := by omega
        simp only [hFull, h1, hjm, ↓reduceDIte]
        exact hMid' j hjm
      · have hjeq : j + 1 = m := by omega
        have h1 : j < m := by omega
        have h2 : ¬ j + 1 < m := hjm
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hFull, h1, h2,
          ↓reduceDIte]
        have htop := hTop' (by omega : 0 < m) (hjeq ▸ x)
        have hhp : hLast (d m (Nat.lt_succ_self m) (hjeq ▸ x)) = sLast (π' (hjeq ▸ x)) := by
          simp only [hLast, LinearMap.comp_apply]
          congr 1
          exact hpTop_id (π' (hjeq ▸ x))
        revert htop hhp
        generalize_proofs _ _ _ _ _
        cases hjeq
        intro htop hhp
        have htop' : d j (Nat.lt_succ_of_lt h1) (hPrev j h1 x) = x - sLast (π' x) := by
          simpa [d'] using htop
        rw [htop', hhp, sub_add_cancel]
    · intro _ x
      have hs := LinearMap.congr_fun hπsLast (pTop x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hs
      have hval : d m (Nat.lt_succ_self m) (sLast (pTop x)) = (pTop x).1 := congrArg Subtype.val hs
      simpa [hFull, hLast, pTop] using hval

end BoundedTopContractionAux

section BoundedTopContractionMain

variable {R : Type*} [Ring R]

/-- Downward inductive splitting of a bounded exact-below-top complex of projective `R`-modules
with projective top cohomology `J = Ω n / im d_{n-1}` (universe-polymorphic in `J`). -/
theorem exists_downwardSplitting_of_projective {n : ℕ} {Ω : ℕ → Type*} {J : Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)] [∀ k, Module.Projective R (Ω k)]
    [AddCommGroup J] [Module R J] [Module.Projective R J]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
    (πTop : Ω n →ₗ[R] J)
    (hπSurj : Function.Surjective πTop)
    (hπKer : ∀ (hn : 0 < n),
      LinearMap.ker πTop =
        LinearMap.range ((Nat.sub_add_cancel hn ▸ d (n - 1) (by omega) :
          Ω (n - 1) →ₗ[R] Ω n)))
    (hZeroKer : n = 0 → LinearMap.ker πTop = ⊥)
    (hInj0 : ∀ (hn : 0 < n), Function.Injective (d 0 hn))
    (hExact : ∀ (j : ℕ) (hj : j + 1 < n),
      LinearMap.ker (d (j + 1) hj) = LinearMap.range (d j (by omega))) :
    ∃ (σTop : J →ₗ[R] Ω n) (h : ∀ k : ℕ, k < n → Ω (k + 1) →ₗ[R] Ω k),
      πTop ∘ₗ σTop = LinearMap.id ∧
      (∀ (hn : 0 < n), h 0 hn ∘ₗ d 0 hn = LinearMap.id) ∧
      (∀ (j : ℕ) (hj : j + 1 < n),
        d j (by omega) ∘ₗ h j (by omega) + h (j + 1) hj ∘ₗ d (j + 1) hj = LinearMap.id) ∧
      (∀ (hn : 0 < n) (x : Ω n),
        (Nat.sub_add_cancel hn ▸ d (n - 1) (by omega)
          (h (n - 1) (by omega) (Nat.sub_add_cancel hn |>.symm ▸ x)) : Ω n) =
        x - σTop (πTop x)) ∧
      (n = 0 → σTop ∘ₗ πTop = LinearMap.id) := by
  -- Transport `J` to `Ω n ⧸ LinearMap.ker πTop` (which lives in the same universe as `Ω k`) via
  -- the first isomorphism theorem, apply the same-universe auxiliary theorem, and transport back.
  let e : (Ω n ⧸ LinearMap.ker πTop) ≃ₗ[R] J :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker πTop) πTop le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
        fun y ↦ let ⟨x, hx⟩ := hπSurj y; ⟨Submodule.Quotient.mk x, hx⟩⟩
  have : Module.Projective R (Ω n ⧸ LinearMap.ker πTop) :=
    Module.Projective.of_equiv e.symm
  let πQ : Ω n →ₗ[R] (Ω n ⧸ LinearMap.ker πTop) := (LinearMap.ker πTop).mkQ
  have hkerQ : LinearMap.ker πQ = LinearMap.ker πTop := Submodule.ker_mkQ _
  obtain ⟨σQ, h, hπQσ, hZero, hMid, hTop, hZeroTop⟩ :=
    exists_downwardSplitting_of_projective_aux d πQ (Submodule.mkQ_surjective _)
      (fun hn ↦ hkerQ.trans (hπKer hn))
      (fun h0 ↦ hkerQ.trans (hZeroKer h0)) hInj0 hExact
  refine ⟨σQ ∘ₗ e.symm.toLinearMap, h, ?_, hZero, hMid, ?_, ?_⟩
  · refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    have h1 : πQ (σQ (e.symm y)) = e.symm y := LinearMap.congr_fun hπQσ (e.symm y)
    have h2 : e (πQ (σQ (e.symm y))) = πTop (σQ (e.symm y)) := rfl
    rw [← h2, h1, e.apply_symm_apply]
  · intro hn x
    have h1 : e.symm (πTop x) = πQ x := by
      apply e.injective; rw [e.apply_symm_apply]; rfl
    simpa [LinearMap.comp_apply, h1] using hTop hn x
  · intro h0
    refine LinearMap.ext fun x ↦ ?_
    have h1 : e.symm (πTop x) = πQ x := by
      apply e.injective; rw [e.apply_symm_apply]; rfl
    simpa [LinearMap.comp_apply, h1] using LinearMap.congr_fun (hZeroTop h0) x

/-- **Finite-Jacobian Downward-Splitting Contraction (`thm:v5-HPL-GM`, Part 1).**
Any bounded complex `Ω 0 → ⋯ → Ω n` of projective `R`-modules exact below degree `n` with
projective top cohomology `J` admits an `R`-linear `LinearSpecialContraction` onto `(J, 0)`. -/
def boundedComplexTopContraction {n : ℕ} {Ω : ℕ → Type*} {J : Type*}
    [∀ k, AddCommGroup (Ω k)] [∀ k, Module R (Ω k)] [∀ k, Module.Projective R (Ω k)]
    [AddCommGroup J] [Module R J] [Module.Projective R J]
    (d : ∀ k : ℕ, k < n → Ω k →ₗ[R] Ω (k + 1))
    (πTop : Ω n →ₗ[R] J)
    (hπSurj : Function.Surjective πTop)
    (hπKer : ∀ (hn : 0 < n),
      LinearMap.ker πTop =
        LinearMap.range ((Nat.sub_add_cancel hn ▸ d (n - 1) (by omega) :
          Ω (n - 1) →ₗ[R] Ω n)))
    (hZeroKer : n = 0 → LinearMap.ker πTop = ⊥)
    (hInj0 : ∀ (hn : 0 < n), Function.Injective (d 0 hn))
    (hExact : ∀ (j : ℕ) (hj : j + 1 < n),
      LinearMap.ker (d (j + 1) hj) = LinearMap.range (d j (by omega))) :
    LinearSpecialContraction (boundedComplexTotalDiff d) (0 : Module.End R J) := by
  have hd : ∀ (j : ℕ) (hj : j + 1 < n), d (j + 1) hj ∘ₗ d j (by omega) = 0 := by
    intro j hj
    refine LinearMap.ext fun x ↦ ?_
    have hmem : d j (by omega) x ∈ LinearMap.ker (d (j + 1) hj) := by
      rw [hExact j hj]; exact ⟨x, rfl⟩
    exact LinearMap.mem_ker.mp hmem
  have hπd : ∀ (hn : 0 < n),
      πTop ∘ₗ (Nat.sub_add_cancel hn ▸ d (n - 1) (by omega) : Ω (n - 1) →ₗ[R] Ω n) = 0 := by
    intro hn
    refine LinearMap.ext fun x ↦ ?_
    have hmem : (Nat.sub_add_cancel hn ▸ d (n - 1) (by omega) : Ω (n - 1) →ₗ[R] Ω n) x ∈
        LinearMap.ker πTop := by
      rw [hπKer hn]; exact ⟨x, rfl⟩
    exact LinearMap.mem_ker.mp hmem
  have hex := exists_downwardSplitting_of_projective d πTop hπSurj hπKer hZeroKer hInj0 hExact
  exact boundedComplexTopContractionOfSplit d hd hex.choose πTop
    hex.choose_spec.choose_spec.1 hπd hex.choose_spec.choose
    hex.choose_spec.choose_spec.2.1 hex.choose_spec.choose_spec.2.2.1
    hex.choose_spec.choose_spec.2.2.2.1 hex.choose_spec.choose_spec.2.2.2.2

end BoundedTopContractionMain

/-! ### 2. Complete `u`-Adic Filtration and `u`-Adic HPL Perturbation -/

section UAdicHPL

/-- The `u`-adic descending filtration `F_k = {F : M⟦u⟧ | ∀ m < k, coeff_m F = 0}` on
module-valued formal power series `M⟦u⟧`. -/
def powerSeriesFiltration (R₀ M : Type*) [CommRing R₀] [AddCommGroup M] [Module R₀ M]
    (k : ℕ) : Submodule R₀ (M⟦X⟧) where
  carrier := {F | ∀ m < k, PowerSeries.moduleCoeff R₀ m F = 0}
  add_mem' {F G} hF hG m hm := by rw [map_add, hF m hm, hG m hm, add_zero]
  zero_mem' m _ := map_zero _
  smul_mem' r {F} hF m hm := by rw [map_smul, hF m hm, smul_zero]

/-- The `u`-adic filtration on `M⟦u⟧` is complete and separated (`IsCompleteFiltration`). -/
theorem isCompleteFiltration_powerSeriesFiltration (R₀ M : Type*) [CommRing R₀]
    [AddCommGroup M] [Module R₀ M] :
    IsCompleteFiltration (powerSeriesFiltration R₀ M) where
  antitone k₁ k₂ hle F hF m hm := hF m (lt_of_lt_of_le hm hle)
  eq_zero_of_forall_mem F hF := PowerSeries.ext_moduleCoeff R₀ fun m ↦ by
    rw [map_zero]
    exact hF (m + 1) m (Nat.lt_succ_self m)
  exists_limit x hx := by
    refine ⟨PowerSeries.mk fun m ↦ PowerSeries.moduleCoeff R₀ m (x (m + 1)), fun n m hm ↦ ?_⟩
    rw [map_sub, PowerSeries.moduleCoeff_mk]
    have hconst : ∀ (k : ℕ), PowerSeries.moduleCoeff R₀ m (x (m + 1 + k)) =
        PowerSeries.moduleCoeff R₀ m (x (m + 1)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep := hx (m + 1 + k) m (by omega)
        rw [map_sub, sub_eq_zero] at hstep
        exact hstep.trans ih
    have hle : m + 1 ≤ n := hm
    have hnk : m + 1 + (n - (m + 1)) = n := Nat.add_sub_cancel' hle
    have heq := hconst (n - (m + 1))
    rw [hnk] at heq
    rw [heq, sub_self]

variable {R₀ M N : Type*} [CommRing R₀]
  [AddCommGroup M] [Module R₀ M] [AddCommGroup N] [Module R₀ N]

@[simp]
theorem mem_powerSeriesFiltration_iff (k : ℕ) (F : M⟦X⟧) :
    F ∈ powerSeriesFiltration R₀ M k ↔ ∀ m < k, PowerSeries.moduleCoeff R₀ m F = 0 := Iff.rfl

@[simp]
theorem powerSeriesFiltration_zero : powerSeriesFiltration R₀ M 0 = ⊤ := by
  ext F; simp

/-- Coefficientwise lifting of a `LinearSpecialContraction` from `(M, dM)` onto `(N, dN)` to
module-valued power series `(M⟦u⟧, liftLinear dM)` onto `(N⟦u⟧, liftLinear dN)`. -/
def LinearSpecialContraction.liftPowerSeries {dM : Module.End R₀ M} {dN : Module.End R₀ N}
    (c : LinearSpecialContraction dM dN) :
    LinearSpecialContraction (PowerSeries.liftLinear dM) (PowerSeries.liftLinear dN) where
  incl := PowerSeries.liftLinear c.incl
  proj := PowerSeries.liftLinear c.proj
  homotopy := PowerSeries.liftLinear c.homotopy
  dM_comp_incl := by
    rw [← PowerSeries.liftLinear_comp, c.dM_comp_incl, PowerSeries.liftLinear_comp]
  proj_comp_dM := by
    rw [← PowerSeries.liftLinear_comp, c.proj_comp_dM, PowerSeries.liftLinear_comp]
  proj_comp_incl := by
    rw [← PowerSeries.liftLinear_comp, c.proj_comp_incl, PowerSeries.liftLinear_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine LinearMap.ext fun F ↦ PowerSeries.ext_moduleCoeff R₀ fun m ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub, PowerSeries.moduleCoeff_liftLinear]
    exact LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM
      (PowerSeries.moduleCoeff R₀ m F)
  homotopy_comp_incl := by
    rw [← PowerSeries.liftLinear_comp, c.homotopy_comp_incl, PowerSeries.liftLinear_zero]
  proj_comp_homotopy := by
    rw [← PowerSeries.liftLinear_comp, c.proj_comp_homotopy, PowerSeries.liftLinear_zero]
  homotopy_comp_homotopy := by
    rw [← PowerSeries.liftLinear_comp, c.homotopy_comp_homotopy, PowerSeries.liftLinear_zero]

@[simp, grind =]
theorem LinearSpecialContraction.liftPowerSeries_incl {dM : Module.End R₀ M} {dN : Module.End R₀ N}
    (c : LinearSpecialContraction dM dN) :
    c.liftPowerSeries.incl = PowerSeries.liftLinear c.incl := rfl

@[simp, grind =]
theorem LinearSpecialContraction.liftPowerSeries_proj {dM : Module.End R₀ M} {dN : Module.End R₀ N}
    (c : LinearSpecialContraction dM dN) :
    c.liftPowerSeries.proj = PowerSeries.liftLinear c.proj := rfl

@[simp, grind =]
theorem LinearSpecialContraction.liftPowerSeries_homotopy {dM : Module.End R₀ M}
    {dN : Module.End R₀ N} (c : LinearSpecialContraction dM dN) :
    c.liftPowerSeries.homotopy = PowerSeries.liftLinear c.homotopy := rfl

/-- The `u`-shift operator `u • liftLinear f` on `M⟦u⟧`, shifting every coefficient up by one
power of `u`: `(u • liftLinear f)(F)₀ = 0` and `(u • liftLinear f)(F)_{m+1} = f (F_m)`. -/
def uShiftLift (f : Module.End R₀ M) : Module.End R₀ (M⟦X⟧) where
  toFun F := PowerSeries.mk fun m ↦
    match m with
    | 0 => 0
    | m + 1 => f (PowerSeries.moduleCoeff R₀ m F)
  map_add' F G := PowerSeries.ext_moduleCoeff R₀ fun m ↦ by
    cases m <;> simp
  map_smul' r F := PowerSeries.ext_moduleCoeff R₀ fun m ↦ by
    cases m <;> simp

@[simp]
theorem moduleCoeff_uShiftLift_zero (f : Module.End R₀ M) (F : M⟦X⟧) :
    PowerSeries.moduleCoeff R₀ 0 (uShiftLift f F) = 0 := by
  simp [uShiftLift]

@[simp]
theorem moduleCoeff_uShiftLift_succ (f : Module.End R₀ M) (m : ℕ) (F : M⟦X⟧) :
    PowerSeries.moduleCoeff R₀ (m + 1) (uShiftLift f F) =
      f (PowerSeries.moduleCoeff R₀ m F) := by
  simp [uShiftLift]

/-- `uShiftLift f` strictly raises the `u`-adic filtration by `1`. -/
theorem map_uShiftLift_powerSeriesFiltration_le (f : Module.End R₀ M) (k : ℕ) :
    (powerSeriesFiltration R₀ M k).map (uShiftLift f) ≤ powerSeriesFiltration R₀ M (k + 1) := by
  rintro _ ⟨F, hF, rfl⟩ m hm
  cases m with
  | zero => simp
  | succ m =>
    rw [moduleCoeff_uShiftLift_succ, hF m (Nat.lt_of_succ_lt_succ hm), map_zero]

/-- `liftLinear g` preserves the `u`-adic filtration. -/
theorem map_liftLinear_powerSeriesFiltration_le (g : Module.End R₀ M) (k : ℕ) :
    (powerSeriesFiltration R₀ M k).map (PowerSeries.liftLinear g) ≤
      powerSeriesFiltration R₀ M k := by
  rintro _ ⟨F, hF, rfl⟩ m hm
  rw [PowerSeries.moduleCoeff_liftLinear, hF m hm, map_zero]

/-- If `d₀² = 0`, `d_dR² = 0`, and `d₀ d_dR + d_dR d₀ = 0`, then `d₀ + u • d_dR` squares to `0`
on `M⟦u⟧`. -/
theorem liftLinear_add_uShiftLift_sq {d₀ dR : Module.End R₀ M}
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0) :
    (PowerSeries.liftLinear d₀ + uShiftLift dR) ∘ₗ (PowerSeries.liftLinear d₀ + uShiftLift dR) =
      PowerSeries.liftLinear d₀ ∘ₗ PowerSeries.liftLinear d₀ := by
  refine LinearMap.ext fun F ↦ PowerSeries.ext_moduleCoeff R₀ fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
    PowerSeries.moduleCoeff_liftLinear]
  have hd0x : d₀ (d₀ (PowerSeries.moduleCoeff R₀ m F)) = 0 := LinearMap.congr_fun hd₀ _
  cases m with
  | zero => simp [hd0x]
  | succ m =>
    have hanti' := LinearMap.congr_fun hanti (PowerSeries.moduleCoeff R₀ m F)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti'
    cases m with
    | zero =>
      simp only [moduleCoeff_uShiftLift_succ, moduleCoeff_uShiftLift_zero, map_zero,
        PowerSeries.moduleCoeff_liftLinear, hd0x, zero_add, add_zero]
      rw [add_comm]
      exact hanti'
    | succ m =>
      have hdRx : dR (dR (PowerSeries.moduleCoeff R₀ m F)) = 0 := LinearMap.congr_fun hdR _
      simp only [moduleCoeff_uShiftLift_succ, PowerSeries.moduleCoeff_liftLinear, hd0x, hdRx,
        zero_add, add_zero]
      rw [add_comm]
      exact hanti'

/-- Invertibility of `1 + (u • d_dR) ∘ h` on `M⟦u⟧` via the complete filtered perturbation
lemma `LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isCompleteFiltration`. -/
theorem isUnit_one_add_uShiftLift_mul_homotopy {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N)) :
    IsUnit (1 + uShiftLift dR * c.liftPowerSeries.homotopy) :=
  c.liftPowerSeries.isUnit_one_add_mul_homotopy_of_isCompleteFiltration
    (uShiftLift dR) powerSeriesFiltration_zero
    (map_liftLinear_powerSeriesFiltration_le c.homotopy)
    (map_uShiftLift_powerSeriesFiltration_le dR)
    (isCompleteFiltration_powerSeriesFiltration R₀ M)

/-- **`u`-Adic HPL Perturbed Special Contraction (`thm:v5-HPL-GM`, Part 2).**
For any special contraction `c` of `(M, d₀)` onto `(N, 0)` and a perturbation `d_dR` with
`d₀² = 0`, `d_dR² = 0`, `d₀ d_dR + d_dR d₀ = 0`, complete-filtered HPL yields a
`LinearSpecialContraction` of `(M⟦u⟧, d₀ + u • d_dR)` onto `(N⟦u⟧, d')`. -/
def uAdicPerturbedContraction {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0) :
    LinearSpecialContraction
      (PowerSeries.liftLinear d₀ + uShiftLift dR)
      (c.liftPowerSeries.perturbedDifferential (uShiftLift dR)) :=
  c.liftPowerSeries.perturb (uShiftLift dR)
    (liftLinear_add_uShiftLift_sq hd₀ hdR hanti)
    (isUnit_one_add_uShiftLift_mul_homotopy c)

/-- When `d_dR ∘ i = 0` (as holds when `i : J → Ω^n` lands in top-degree forms where `d_dR = 0`),
the perturbed inclusion is unchanged (`i' = i`). -/
theorem uAdicPerturbedContraction_incl_eq_of_comp_incl_eq_zero {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0)
    (hkill : dR ∘ₗ c.incl = 0) :
    (uAdicPerturbedContraction c hd₀ hdR hanti).incl = PowerSeries.liftLinear c.incl := by
  have hQ_incl : uShiftLift dR ∘ₗ PowerSeries.liftLinear c.incl = 0 := by
    refine LinearMap.ext fun F ↦ PowerSeries.ext_moduleCoeff R₀ fun m ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
        moduleCoeff_uShiftLift_succ, PowerSeries.moduleCoeff_liftLinear]
      exact LinearMap.congr_fun hkill _
  have hX_incl : c.liftPowerSeries.perturbationSeries (uShiftLift dR) ∘ₗ
      c.liftPowerSeries.incl = 0 := by
    rw [LinearSpecialContraction.perturbationSeries_def]
    change (Ring.inverse (1 + uShiftLift dR * c.liftPowerSeries.homotopy) ∘ₗ uShiftLift dR) ∘ₗ
      PowerSeries.liftLinear c.incl = 0
    rw [LinearMap.comp_assoc, hQ_incl, LinearMap.comp_zero]
  rw [uAdicPerturbedContraction, LinearSpecialContraction.perturb_incl,
    hX_incl, LinearMap.comp_zero, sub_zero,
    LinearSpecialContraction.liftPowerSeries_incl]

/-- When `d_dR ∘ i = 0`, the perturbed differential on `N⟦u⟧` is identically `0`. -/
theorem uAdicPerturbedDiff_eq_zero_of_comp_incl_eq_zero {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hkill : dR ∘ₗ c.incl = 0) :
    c.liftPowerSeries.perturbedDifferential (uShiftLift dR) = 0 := by
  have hQ_incl : uShiftLift dR ∘ₗ PowerSeries.liftLinear c.incl = 0 := by
    refine LinearMap.ext fun F ↦ PowerSeries.ext_moduleCoeff R₀ fun m ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
        moduleCoeff_uShiftLift_succ, PowerSeries.moduleCoeff_liftLinear]
      exact LinearMap.congr_fun hkill _
  have hX_incl : c.liftPowerSeries.perturbationSeries (uShiftLift dR) ∘ₗ
      c.liftPowerSeries.incl = 0 := by
    rw [LinearSpecialContraction.perturbationSeries_def]
    change (Ring.inverse (1 + uShiftLift dR * c.liftPowerSeries.homotopy) ∘ₗ uShiftLift dR) ∘ₗ
      PowerSeries.liftLinear c.incl = 0
    rw [LinearMap.comp_assoc, hQ_incl, LinearMap.comp_zero]
  rw [LinearSpecialContraction.perturbedDifferential_def, hX_incl, LinearMap.comp_zero,
    add_zero, PowerSeries.liftLinear_zero]

/-- **Cohomology Isomorphism `H(Ω⟦u⟧, d₀ + u d_dR) ≃ₗ[R₀] J⟦u⟧` (`thm:v5-HPL-GM`, Part 3).**
When `d_dR ∘ i = 0`, the perturbed HPL contraction identifies the homology of `(M⟦u⟧, d₀ + u d_dR)`
canonically with `N⟦u⟧`. -/
def uAdicPerturbedHomologyEquiv {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0)
    (hkill : dR ∘ₗ c.incl = 0) :
    (PowerSeries.liftLinear d₀ + uShiftLift dR).homology
      (by
        rw [liftLinear_add_uShiftLift_sq hd₀ hdR hanti, ← PowerSeries.liftLinear_comp, hd₀,
          PowerSeries.liftLinear_zero]) ≃ₗ[R₀] N⟦X⟧ := by
  have hsq : (PowerSeries.liftLinear d₀ + uShiftLift dR) ∘ₗ
      (PowerSeries.liftLinear d₀ + uShiftLift dR) = 0 := by
    rw [liftLinear_add_uShiftLift_sq hd₀ hdR hanti, ← PowerSeries.liftLinear_comp, hd₀,
      PowerSeries.liftLinear_zero]
  have hdN0 : c.liftPowerSeries.perturbedDifferential (uShiftLift dR) = 0 :=
    uAdicPerturbedDiff_eq_zero_of_comp_incl_eq_zero c hkill
  let c' := uAdicPerturbedContraction c hd₀ hdR hanti
  have hd' : c.liftPowerSeries.perturbedDifferential (uShiftLift dR) ∘ₗ
      c.liftPowerSeries.perturbedDifferential (uShiftLift dR) = 0 := by
    rw [hdN0, LinearMap.comp_zero]
  have hid : (LinearEquiv.refl R₀ (N⟦X⟧)).toLinearMap ∘ₗ
      c.liftPowerSeries.perturbedDifferential (uShiftLift dR) =
      (0 : Module.End R₀ (N⟦X⟧)) ∘ₗ (LinearEquiv.refl R₀ (N⟦X⟧)).toLinearMap := by
    rw [hdN0]; simp
  exact ((c'.toHomologyEquiv hsq).trans
    ((LinearEquiv.refl R₀ (N⟦X⟧)).homologyEquiv _ (by ext; simp) hid)).trans
    (zeroDiffHomologyEquiv R₀ (N⟦X⟧))

/-- **`u`-Scaled Transferred Gauss–Manin Connection (`thm:v5-HPL-GM`, Part 4).**
Given fiberwise derivative `baseConnM : Module.End k M` and an `R₀`-linear operator
`μ : Module.End R₀ M` (representing `∂_t f • id`, the residue term of `u • ∇ = u • ∂_t + ∂_t f`),
the `u`-scaled transferred connection on `N⟦u⟧` is `u • ∇_N := p' ∘ (u • baseConnM + μ) ∘ i'`. -/
def uScaledTransferredConn {k : Type*} [CommRing k] [Algebra k R₀]
    [Module k M] [IsScalarTower k R₀ M] [Module k N] [IsScalarTower k R₀ N]
    {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0)
    (baseConnM : Module.End k M) (μ : Module.End R₀ M) : Module.End k (N⟦X⟧) :=
  let c' := uAdicPerturbedContraction c hd₀ hdR hanti
  let uBaseConn : Module.End k (M⟦X⟧) :=
    { toFun := fun F ↦ PowerSeries.mk fun m ↦
        match m with
        | 0 => 0
        | m + 1 => baseConnM (PowerSeries.moduleCoeff R₀ m F)
      map_add' := fun F G ↦ PowerSeries.ext_moduleCoeff R₀ fun m ↦ by cases m <;> simp
      map_smul' := fun r F ↦ PowerSeries.ext_moduleCoeff R₀ fun m ↦ by cases m <;> simp }
  (c'.proj.restrictScalars k) ∘ₗ (uBaseConn + (PowerSeries.liftLinear μ).restrictScalars k) ∘ₗ
    (c'.incl.restrictScalars k)

/-- **Exact Leading-Order Residue of `u • ∇_N` at `u = 0`.**
When `d_dR ∘ i = 0`, the `u^0`-coefficient of `(u • ∇_N)(F)` is `p (μ (i F₀))` (multiplication by
`∂_t f` on the Jacobian module `J`), demonstrating that `∇_N` has at most a simple pole `u⁻¹` with
explicit residue `p ∘ μ ∘ i`. -/
theorem uScaledTransferredConn_coeff_zero {k : Type*} [CommRing k] [Algebra k R₀]
    [Module k M] [IsScalarTower k R₀ M] [Module k N] [IsScalarTower k R₀ N]
    {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0)
    (hkill : dR ∘ₗ c.incl = 0)
    (baseConnM : Module.End k M) (μ : Module.End R₀ M) (F : N⟦X⟧) :
    PowerSeries.moduleCoeff R₀ 0 (uScaledTransferredConn c hd₀ hdR hanti baseConnM μ F) =
      c.proj (μ (c.incl (PowerSeries.moduleCoeff R₀ 0 F))) := by
  have hi' := uAdicPerturbedContraction_incl_eq_of_comp_incl_eq_zero c hd₀ hdR hanti hkill
  have hX_zero (G : M⟦X⟧) :
      PowerSeries.moduleCoeff R₀ 0
        (c.liftPowerSeries.perturbationSeries (uShiftLift dR) G) = 0 := by
    have hmem := c.liftPowerSeries.perturbationSeries_apply_mem (uShiftLift dR)
      powerSeriesFiltration_zero (map_liftLinear_powerSeriesFiltration_le c.homotopy)
      (map_uShiftLift_powerSeriesFiltration_le dR)
      (isCompleteFiltration_powerSeriesFiltration R₀ M).antitone
      (m := 0) (z := G) (by simp)
    exact hmem 0 (Nat.zero_lt_one)
  simp only [uScaledTransferredConn, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.restrictScalars_apply, hi']
  rw [uAdicPerturbedContraction, LinearSpecialContraction.perturb_proj]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply,
    LinearSpecialContraction.liftPowerSeries_proj, map_sub,
    PowerSeries.moduleCoeff_liftLinear, hX_zero, map_zero, sub_zero, map_add,
    LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.moduleCoeff_mk, zero_add]

/-- The `u`-scaled transferred connection satisfies the `u`-scaled Leibniz rule
`(u • ∇_N)(r • F) = u • (D r • F) + r • (u • ∇_N)(F)` for every `r : R₀` whenever `baseConnM` is
a covariant derivative along `D : Derivation k R₀ R₀`. -/
theorem uScaledTransferredConn_leibniz {k : Type*} [CommRing k] [Algebra k R₀]
    [Module k M] [IsScalarTower k R₀ M] [Module k N] [IsScalarTower k R₀ N]
    {D : Derivation k R₀ R₀} {d₀ dR : Module.End R₀ M}
    (c : LinearSpecialContraction d₀ (0 : Module.End R₀ N))
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hdR : dR ∘ₗ dR = 0) (hanti : d₀ ∘ₗ dR + dR ∘ₗ d₀ = 0)
    {baseConnM : Module.End k M} (hbaseM : IsCovariantDeriv D baseConnM) (μ : Module.End R₀ M)
    (r : R₀) (F : N⟦X⟧) :
    uScaledTransferredConn c hd₀ hdR hanti baseConnM μ (r • F) =
      uShiftLift (LinearMap.id (R := R₀) (M := N)) (D r • F) +
        r • uScaledTransferredConn c hd₀ hdR hanti baseConnM μ F := by
  let c' := uAdicPerturbedContraction c hd₀ hdR hanti
  have hpi' : c'.proj ∘ₗ c'.incl = LinearMap.id := c'.proj_comp_incl
  have hu_leib (G : M⟦X⟧) :
      PowerSeries.mk (fun m ↦ match m with
        | 0 => 0
        | m + 1 => baseConnM (PowerSeries.moduleCoeff R₀ m (r • G))) =
      uShiftLift (LinearMap.id (R := R₀) (M := M)) (D r • G) +
        r • PowerSeries.mk (fun m ↦ match m with
          | 0 => 0
          | m + 1 => baseConnM (PowerSeries.moduleCoeff R₀ m G)) := by
    apply PowerSeries.ext_moduleCoeff R₀
    intro m
    cases m with
    | zero => simp
    | succ m =>
      simp only [PowerSeries.moduleCoeff_mk, map_add, map_smul, moduleCoeff_uShiftLift_succ,
        LinearMap.id_apply, hbaseM r]
  have hshift_proj (G : M⟦X⟧) :
      c'.proj (uShiftLift (LinearMap.id (R := R₀) (M := M)) G) =
        uShiftLift (LinearMap.id (R := R₀) (M := N)) (c'.proj G) := by
    have hcomm_lift (f : M →ₗ[R₀] N) (H : M⟦X⟧) :
        PowerSeries.liftLinear f (uShiftLift (LinearMap.id (R := R₀) (M := M)) H) =
          uShiftLift (LinearMap.id (R := R₀) (M := N)) (PowerSeries.liftLinear f H) := by
      apply PowerSeries.ext_moduleCoeff R₀; intro m; cases m <;> simp
    have hcomm_liftM (f : Module.End R₀ M) (H : M⟦X⟧) :
        PowerSeries.liftLinear f (uShiftLift (LinearMap.id (R := R₀) (M := M)) H) =
          uShiftLift (LinearMap.id (R := R₀) (M := M)) (PowerSeries.liftLinear f H) := by
      apply PowerSeries.ext_moduleCoeff R₀; intro m; cases m <;> simp
    have hcomm_uShift (f : Module.End R₀ M) (H : M⟦X⟧) :
        uShiftLift f (uShiftLift (LinearMap.id (R := R₀) (M := M)) H) =
          uShiftLift (LinearMap.id (R := R₀) (M := M)) (uShiftLift f H) := by
      apply PowerSeries.ext_moduleCoeff R₀
      intro m
      cases m with
      | zero => simp
      | succ m => cases m <;> simp
    have hU := isUnit_one_add_uShiftLift_mul_homotopy (dR := dR) c
    have hT_comm : (1 + uShiftLift dR * c.liftPowerSeries.homotopy) *
        uShiftLift (LinearMap.id (R := R₀) (M := M)) =
      uShiftLift (LinearMap.id (R := R₀) (M := M)) *
        (1 + uShiftLift dR * c.liftPowerSeries.homotopy) := by
      refine LinearMap.ext fun H ↦ ?_
      simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, map_add,
        LinearSpecialContraction.liftPowerSeries_homotopy, hcomm_liftM, hcomm_uShift]
    have hinv_comm :
        Ring.inverse (1 + uShiftLift dR * c.liftPowerSeries.homotopy) *
          uShiftLift (LinearMap.id (R := R₀) (M := M)) =
        uShiftLift (LinearMap.id (R := R₀) (M := M)) *
          Ring.inverse (1 + uShiftLift dR * c.liftPowerSeries.homotopy) := by
      obtain ⟨u, hu⟩ := hU
      rw [← hu, Ring.inverse_unit]
      calc (↑u⁻¹ : Module.End R₀ (M⟦X⟧)) * uShiftLift LinearMap.id
          = ↑u⁻¹ * (uShiftLift LinearMap.id * (↑u * ↑u⁻¹)) := by simp
        _ = ↑u⁻¹ * ((↑u * uShiftLift LinearMap.id) * ↑u⁻¹) := by
          rw [← mul_assoc (uShiftLift LinearMap.id), hu, ← hT_comm, ← hu]
        _ = (↑u⁻¹ * ↑u) * (uShiftLift LinearMap.id * ↑u⁻¹) := by simp [mul_assoc]
        _ = uShiftLift LinearMap.id * ↑u⁻¹ := by simp
    have hc'proj : c'.proj = c.liftPowerSeries.proj -
        c.liftPowerSeries.proj ∘ₗ
          c.liftPowerSeries.perturbationSeries (uShiftLift dR) ∘ₗ c.liftPowerSeries.homotopy :=
      LinearSpecialContraction.perturb_proj _ _ _ _
    rw [hc'proj]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      LinearSpecialContraction.liftPowerSeries_proj,
      LinearSpecialContraction.liftPowerSeries_homotopy,
      LinearSpecialContraction.perturbationSeries_def,
      mul_apply_eq_comp, hcomm_lift, hcomm_liftM, hcomm_uShift]
    congr 1
    rw [LinearSpecialContraction.liftPowerSeries_homotopy] at hinv_comm
    rw [← mul_apply_eq_comp (Ring.inverse _), hinv_comm, mul_apply_eq_comp, hcomm_lift]
  simp only [uScaledTransferredConn, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change c'.proj (PowerSeries.mk (fun m ↦ match m with
      | 0 => 0 | m + 1 => baseConnM (PowerSeries.moduleCoeff R₀ m (c'.incl (r • F)))) +
      PowerSeries.liftLinear μ (c'.incl (r • F))) =
    uShiftLift LinearMap.id (D r • F) +
      r • c'.proj (PowerSeries.mk (fun m ↦ match m with
        | 0 => 0 | m + 1 => baseConnM (PowerSeries.moduleCoeff R₀ m (c'.incl F))) +
        PowerSeries.liftLinear μ (c'.incl F))
  have hpiF : c'.proj (c'.incl F) = F := LinearMap.congr_fun hpi' F
  rw [map_smul c'.incl, map_smul (PowerSeries.liftLinear μ), hu_leib (c'.incl F),
    map_add, map_add, map_add, map_smul c'.proj, map_smul c'.proj, hshift_proj,
    map_smul c'.proj, hpiF, smul_add, add_assoc]

end UAdicHPL

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `uAdicPerturbedContraction` and `uScaledTransferredConn`:
on `M = R`, `N = R`, `d₀ = 0`, `dR = 0`, and `μ = id`, the perturbed differential vanishes while
the `u^0`-residue of `u • ∇_N` on `C(1)` is `1`. -/
theorem exists_nontrivial_uAdicPerturbedContraction_witness.{u} (R : Type u)
    [CommRing R] [Nontrivial R] :
    ∃ (c : LinearSpecialContraction (0 : Module.End R R) (0 : Module.End R R)),
      c.liftPowerSeries.perturbedDifferential (uShiftLift (0 : Module.End R R)) = 0 ∧
      PowerSeries.moduleCoeff R 0
        (uScaledTransferredConn (dR := (0 : Module.End R R)) c
          (by ext; simp) (by ext; simp) (by ext; simp)
          (0 : Module.End R R) LinearMap.id (PowerSeries.mk fun _ ↦ (1 : R))) = 1 ∧
      PowerSeries.moduleCoeff R 0
        (uScaledTransferredConn (dR := (0 : Module.End R R)) c
          (by ext; simp) (by ext; simp) (by ext; simp)
          (0 : Module.End R R) LinearMap.id (PowerSeries.mk fun _ ↦ (1 : R))) ≠ 0 := by
  let c : LinearSpecialContraction (0 : Module.End R R) (0 : Module.End R R) :=
    { incl := LinearMap.id
      proj := LinearMap.id
      homotopy := 0
      dM_comp_incl := rfl
      proj_comp_dM := rfl
      proj_comp_incl := rfl
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun _ ↦ by simp
      homotopy_comp_incl := LinearMap.ext fun _ ↦ by simp
      proj_comp_homotopy := LinearMap.ext fun _ ↦ by simp
      homotopy_comp_homotopy := LinearMap.ext fun _ ↦ by simp }
  have h0 :
      PowerSeries.moduleCoeff R 0
        (uScaledTransferredConn (dR := (0 : Module.End R R)) c
          (by ext; simp) (by ext; simp) (by ext; simp)
          (0 : Module.End R R) LinearMap.id (PowerSeries.mk fun _ ↦ (1 : R))) = 1 := by
    rw [uScaledTransferredConn_coeff_zero (dR := (0 : Module.End R R)) c
      (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp)]
    simp [c]
  exact ⟨c, uAdicPerturbedDiff_eq_zero_of_comp_incl_eq_zero c (by ext; simp), h0, by
    rw [h0]; exact one_ne_zero⟩

/-- Negative witness showing that `d_dR ∘ i = 0` is essential for the perturbed differential on
`N⟦u⟧` to vanish: for the square-zero perturbation `dR (x, y) = (0, x)` on `R × R`, the perturbed
differential on `(R × R)⟦u⟧` is nonzero. -/
theorem uAdicPerturbedDiff_nonzero_counterexample.{u} (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (dR : Module.End R (R × R))
      (c : LinearSpecialContraction (0 : Module.End R (R × R)) (0 : Module.End R (R × R))),
      dR ∘ₗ dR = 0 ∧
      c.liftPowerSeries.perturbedDifferential (uShiftLift dR) ≠ 0 := by
  let dR : Module.End R (R × R) :=
    { toFun := fun p ↦ (0, p.1)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let c : LinearSpecialContraction (0 : Module.End R (R × R)) (0 : Module.End R (R × R)) :=
    { incl := LinearMap.id
      proj := LinearMap.id
      homotopy := 0
      dM_comp_incl := rfl
      proj_comp_dM := rfl
      proj_comp_incl := rfl
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun _ ↦ by simp
      homotopy_comp_incl := LinearMap.ext fun _ ↦ by simp
      proj_comp_homotopy := LinearMap.ext fun _ ↦ by simp
      homotopy_comp_homotopy := LinearMap.ext fun _ ↦ by simp }
  refine ⟨dR, c, LinearMap.ext fun p ↦ by simp [dR], ?_⟩
  intro hzero
  have h1 := LinearMap.congr_fun hzero (PowerSeries.mk fun _ ↦ ((1 : R), (0 : R)))
  have hcoeff := congrArg (fun F ↦ (PowerSeries.moduleCoeff R 1 F).2) h1
  have hhom0 : c.liftPowerSeries.homotopy = 0 := by
    rw [LinearSpecialContraction.liftPowerSeries_homotopy]
    exact PowerSeries.liftLinear_zero
  have hproj1 : c.liftPowerSeries.proj = LinearMap.id := by
    rw [LinearSpecialContraction.liftPowerSeries_proj]
    exact PowerSeries.liftLinear_id
  have hincl1 : c.liftPowerSeries.incl = LinearMap.id := by
    rw [LinearSpecialContraction.liftPowerSeries_incl]
    exact PowerSeries.liftLinear_id
  rw [LinearSpecialContraction.perturbedDifferential_def,
    LinearSpecialContraction.perturbationSeries_def, hhom0, hproj1, hincl1,
    PowerSeries.liftLinear_zero, mul_zero, add_zero, Ring.inverse_one, one_mul,
    LinearMap.comp_id, LinearMap.id_comp, zero_add] at hcoeff
  simp only [moduleCoeff_uShiftLift_succ, PowerSeries.moduleCoeff_mk, LinearMap.zero_apply,
    map_zero, Prod.snd_zero, dR, LinearMap.coe_mk, AddHom.coe_mk] at hcoeff
  exact one_ne_zero hcoeff

end Witnesses

end TauCeti
