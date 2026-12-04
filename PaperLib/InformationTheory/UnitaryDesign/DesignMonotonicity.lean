module

public import PaperLib.InformationTheory.UnitaryDesign.FramePotential
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
import TauCeti.RepresentationTheory.Symmetric.TensorAction.SchurWeyl

/-!
# Unitary Design Monotonicity, Weyl Unitarian Trick, and High-Dimension Frame Potentials

Downward monotonicity of unitary `k`-designs (`IsUnitaryDesign.of_le`), the Weyl unitarian trick on
`k`-fold tensor powers (`commute_piKronecker_unitaryGroup_iff_commute_all`), the Schur--Weyl
identification of the unitary tensor commutant dimension (`finrank_unitaryTensorCommutant_eq`),
and the exact evaluation `haarFramePotential k d = k !` whenever `k ≤ Fintype.card d` (with
explicit corollaries for `k = 1, 2, 3`).

All results are proved under the standard Lean axioms.

## Main declarations

* `Matrix.IsUnitaryDesign.of_le`: downward monotonicity in the design order `t ≤ k`.
* `Matrix.commute_piKronecker_unitaryGroup_iff_commute_all`: Weyl unitarian trick characterizing
  commutation with `U^{⊗ k}` for all unitary `U` by commutation with `A^{⊗ k}` for all `A`.
* `Matrix.finrank_unitaryTensorCommutant_eq`: equality of `ℂ`-dimensions between the unitary
  tensor commutant and the symmetric-group tensor action range.
* `Matrix.haarFramePotential_eq_factorial`, `Matrix.haarFramePotential_one`,
  `Matrix.haarFramePotential_two`, `Matrix.haarFramePotential_three`: exact evaluation of
  `haarFramePotential k d` as `k !` when `k ≤ Fintype.card d` and small-order specializations.
-/

public section
noncomputable section

open MeasureTheory
open scoped Nat TensorProduct

namespace Matrix

/-! ### 1. Design-order monotonicity -/

section Monotonicity

variable {d : Type*} [Fintype d] [DecidableEq d]

open scoped Matrix.Norms.L2Operator

private lemma mul_conjTranspose_apply {m : Type*} [Fintype m]
    (A B : Matrix m m ℂ) (x y : m) :
    (A * B * Aᴴ) x y = ∑ α : m, ∑ β : m, A x α * B α β * star (A y β) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma piKronecker_conj_lift_entry {t k : ℕ} (htk : t ≤ k) (x₀ : d)
    {V : Matrix d d ℂ} (hV : V ∈ Matrix.unitaryGroup d ℂ)
    (O : Matrix (Fin t → d) (Fin t → d) ℂ) (σ₀ τ₀ : Fin t → d) :
    let liftO : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.of fun α β ↦
      if (fun j : {j : Fin k // t ≤ j.1} ↦ α j.1) = (fun j ↦ β j.1) then
        O (fun i : Fin t ↦ α (Fin.castLE htk i)) (fun i : Fin t ↦ β (Fin.castLE htk i))
      else 0
    let extFun (f : Fin t → d) : Fin k → d := fun r ↦
      if hr : r.1 < t then f ⟨r.1, hr⟩ else x₀
    (piKronecker (fun _ : Fin k ↦ V) * liftO * (piKronecker (fun _ : Fin k ↦ V))ᴴ)
        (extFun σ₀) (extFun τ₀) =
      (piKronecker (fun _ : Fin t ↦ V) * O * (piKronecker (fun _ : Fin t ↦ V))ᴴ) σ₀ τ₀ := by
  intro liftO extFun
  let splitEquiv : Fin k ≃ Fin t ⊕ {j : Fin k // t ≤ j.1} :=
    { toFun r := if hr : r.1 < t then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r, not_lt.mp hr⟩
      invFun
      | Sum.inl i => Fin.castLE htk i
      | Sum.inr j => j.1
      left_inv r := by by_cases hr : r.1 < t <;> simp [hr]
      right_inv
      | Sum.inl i => by simp [Fin.is_lt]
      | Sum.inr j => by simp [not_lt.mpr j.2] }
  let pairEquiv : (Fin k → d) ≃ (Fin t → d) × ({j : Fin k // t ≤ j.1} → d) :=
    { toFun f := (fun i ↦ f (Fin.castLE htk i), fun j ↦ f j.1)
      invFun p r := if hr : r.1 < t then p.1 ⟨r.1, hr⟩ else p.2 ⟨r, not_lt.mp hr⟩
      left_inv f := funext fun r ↦ by by_cases hr : r.1 < t <;> simp [hr]
      right_inv p := Prod.ext (funext fun i ↦ by simp [Fin.is_lt])
        (funext fun j ↦ by simp [not_lt.mpr j.2]) }
  have hprod_split (M : Matrix d d ℂ) (x y : Fin k → d) :
      (∏ r : Fin k, M (x r) (y r)) =
        (∏ i : Fin t, M (x (Fin.castLE htk i)) (y (Fin.castLE htk i))) *
          (∏ j : {j : Fin k // t ≤ j.1}, M (x j.1) (y j.1)) := by
    have h := Fintype.prod_equiv splitEquiv (fun r ↦ M (x r) (y r))
      (fun z ↦ M (x (splitEquiv.symm z)) (y (splitEquiv.symm z))) (fun r ↦ by simp)
    rw [h, Fintype.prod_sum_type]; rfl
  have hpair₁ (p : (Fin t → d) × ({j : Fin k // t ≤ j.1} → d)) (i : Fin t) :
      pairEquiv.symm p (Fin.castLE htk i) = p.1 i := by simp [pairEquiv, i.2]
  have hpair₂ (p : (Fin t → d) × ({j : Fin k // t ≤ j.1} → d))
      (j : {j : Fin k // t ≤ j.1}) :
      pairEquiv.symm p j.1 = p.2 j := by simp [pairEquiv, not_lt.mpr j.2]
  have hext₁ (f : Fin t → d) (i : Fin t) : extFun f (Fin.castLE htk i) = f i := by
    simp [extFun, i.2]
  have hext₂ (f : Fin t → d) (j : {j : Fin k // t ≤ j.1}) : extFun f j.1 = x₀ := by
    simp [extFun, not_lt.mpr j.2]
  rw [mul_conjTranspose_apply, mul_conjTranspose_apply]
  simp only [piKronecker_apply]
  rw [← Fintype.sum_equiv pairEquiv.symm _ _ (fun _ ↦ rfl)]
  have hinner (α : (Fin t → d) × ({j : Fin k // t ≤ j.1} → d)) :
      (∑ β : Fin k → d, (∏ r : Fin k, V (extFun σ₀ r) (pairEquiv.symm α r)) *
        liftO (pairEquiv.symm α) β * star (∏ r : Fin k, V (extFun τ₀ r) (β r))) =
      ∑ β : (Fin t → d) × ({j : Fin k // t ≤ j.1} → d),
        (∏ r : Fin k, V (extFun σ₀ r) (pairEquiv.symm α r)) *
          liftO (pairEquiv.symm α) (pairEquiv.symm β) *
          star (∏ r : Fin k, V (extFun τ₀ r) (pairEquiv.symm β r)) :=
    (Fintype.sum_equiv pairEquiv.symm _ _ (fun _ ↦ rfl)).symm
  rw [Fintype.sum_prod_type]
  simp_rw [hinner, Fintype.sum_prod_type]
  have hpair_prod (α₁ β₁ : Fin t → d) (α₂ β₂ : {j : Fin k // t ≤ j.1} → d) :
      (∏ r : Fin k, V (extFun σ₀ r) (pairEquiv.symm (α₁, α₂) r)) *
        liftO (pairEquiv.symm (α₁, α₂)) (pairEquiv.symm (β₁, β₂)) *
        star (∏ r : Fin k, V (extFun τ₀ r) (pairEquiv.symm (β₁, β₂) r)) =
      if α₂ = β₂ then
        ((∏ i : Fin t, V (σ₀ i) (α₁ i)) * O α₁ β₁ * star (∏ i : Fin t, V (τ₀ i) (β₁ i))) *
          ∏ j : {j : Fin k // t ≤ j.1}, V x₀ (α₂ j) * star (V x₀ (β₂ j))
      else 0 := by
    rw [hprod_split V (extFun σ₀) (pairEquiv.symm (α₁, α₂)),
      hprod_split V (extFun τ₀) (pairEquiv.symm (β₁, β₂)), star_mul, star_prod, star_prod]
    simp only [liftO, Matrix.of_apply, hpair₁, hpair₂, hext₁, hext₂]
    split_ifs with hpq
    · have ho : O (fun i ↦ α₁ i) (fun i ↦ β₁ i) = O α₁ β₁ := rfl
      rw [ho, star_prod, Finset.prod_mul_distrib]; ring
    · simp only [mul_zero, zero_mul]
  simp_rw [hpair_prod]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hdiag : (∑ α₂ : {j : Fin k // t ≤ j.1} → d,
      ∏ j : {j : Fin k // t ≤ j.1}, V x₀ (α₂ j) * star (V x₀ (α₂ j))) = 1 := by
    rw [← Fintype.prod_sum fun j a ↦ V x₀ a * star (V x₀ a)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hmul : (∑ a : d, V x₀ a * star (V x₀ a)) = (V * Vᴴ) x₀ x₀ := by
      simp [Matrix.mul_apply, conjTranspose_apply]
    rw [hmul, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV, one_apply_eq]
  rw [hdiag, mul_one]

/-- **Design-order monotonicity:** every unitary `k`-design is a unitary `t`-design for all
`t ≤ k`. -/
theorem IsUnitaryDesign.of_le {t k : ℕ} (htk : t ≤ k) {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign k S) : IsUnitaryDesign t S := by
  rw [isUnitaryDesign_def] at hS ⊢
  obtain ⟨hne, hU, htw⟩ := hS
  refine ⟨hne, hU, fun O ↦ ?_⟩
  by_cases hd : Nonempty d
  · obtain ⟨x₀⟩ := hd
    let liftO : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.of fun α β ↦
      if (fun j : {j : Fin k // t ≤ j.1} ↦ α j.1) = (fun j ↦ β j.1) then
        O (fun i : Fin t ↦ α (Fin.castLE htk i)) (fun i : Fin t ↦ β (Fin.castLE htk i))
      else 0
    let extFun (f : Fin t → d) : Fin k → d := fun r ↦
      if hr : r.1 < t then f ⟨r.1, hr⟩ else x₀
    ext σ₀ τ₀
    have htw' := congrFun (congrFun (htw liftO) (extFun σ₀)) (extFun τ₀)
    have hemp : empiricalTensorTwirl S k liftO (extFun σ₀) (extFun τ₀) =
        empiricalTensorTwirl S t O σ₀ τ₀ := by
      simp only [empiricalTensorTwirl_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun V hV ↦
        piKronecker_conj_lift_entry htk x₀ (hU V hV) O σ₀ τ₀
    have hhaar : haarTensorTwirl k liftO (extFun σ₀) (extFun τ₀) =
        haarTensorTwirl t O σ₀ τ₀ := by
      let evk : Matrix (Fin k → d) (Fin k → d) ℂ →L[ℂ] ℂ :=
        ⟨⟨⟨fun M ↦ M (extFun σ₀) (extFun τ₀), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
          continuous_apply_apply _ _⟩
      let evt : Matrix (Fin t → d) (Fin t → d) ℂ →L[ℂ] ℂ :=
        ⟨⟨⟨fun M ↦ M σ₀ τ₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, continuous_apply_apply _ _⟩
      change evk (haarTensorTwirl k liftO) = evt (haarTensorTwirl t O)
      rw [haarTensorTwirl_def, haarTensorTwirl_def,
        ← evk.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj k liftO),
        ← evt.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj t O)]
      congr 1; funext U; exact piKronecker_conj_lift_entry htk x₀ U.2 O σ₀ τ₀
    rwa [hemp, hhaar] at htw'
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hpi (V : Matrix d d ℂ) : piKronecker (fun _ : Fin 0 ↦ V) = 1 := by
        ext α β; have : α = β := funext fun r ↦ r.elim0; subst this; simp [piKronecker_apply]
      rw [empiricalTensorTwirl_def, haarTensorTwirl_def]
      simp_rw [hpi, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ (Nat.cast_ne_zero.mpr hne.card_ne_zero),
        integral_const, probReal_univ, one_smul]
    · have : IsEmpty (Fin t → d) := ⟨fun f ↦ IsEmpty.false (f ⟨0, ht⟩)⟩
      exact Subsingleton.elim _ _

end Monotonicity

/-! ### 2. Weyl unitarian trick and high-dimension Haar frame potential -/

section WeylAndHighDim

private lemma infinite_unitCircle : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  let u : ℝ → ℂ := fun t ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)
  have hnum (t : ℝ) : 1 + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hden (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hmem : ∀ t : ℝ, u t ∈ {z : ℂ | ‖z‖ = 1} := fun t ↦ by
    have hconj : star (1 + (t : ℂ) * Complex.I) = 1 - (t : ℂ) * Complex.I := by simp; ring
    have hnorm : ‖1 - (t : ℂ) * Complex.I‖ = ‖1 + (t : ℂ) * Complex.I‖ := by
      rw [← hconj, norm_star]
    change ‖u t‖ = 1
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (hnum t))]
  have hinj : Function.Injective u := fun t₁ t₂ h ↦ by
    have hc : (1 + (t₁ : ℂ) * Complex.I) * (1 - (t₂ : ℂ) * Complex.I) =
        (1 + (t₂ : ℂ) * Complex.I) * (1 - (t₁ : ℂ) * Complex.I) := by
      simpa [u] using (div_eq_div_iff (hden t₁) (hden t₂)).mp h
    have him := congrArg Complex.im hc
    simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.mul_re] at him
    linarith
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hmem)

private lemma exists_poly_commutator_entry {d : Type*} [Fintype d] {k : ℕ}
    (T : Matrix (Fin k → d) (Fin k → d) ℂ) (A₀ A₁ : Matrix d d ℂ) (σ τ : Fin k → d) :
    ∃ p : Polynomial ℂ, ∀ w : ℂ,
      (T * piKronecker (fun _ : Fin k ↦ A₀ + w • A₁) -
        piKronecker (fun _ : Fin k ↦ A₀ + w • A₁) * T) σ τ = p.eval w := by
  let polyEntry (a b : Fin k → d) : Polynomial ℂ :=
    ∏ r : Fin k, (Polynomial.C (A₀ (a r) (b r)) + Polynomial.C (A₁ (a r) (b r)) * Polynomial.X)
  have heval (a b : Fin k → d) (w : ℂ) :
      (polyEntry a b).eval w = piKronecker (fun _ : Fin k ↦ A₀ + w • A₁) a b := by
    simp [polyEntry, Polynomial.eval_prod, piKronecker_apply, mul_comm _ w]
  refine ⟨∑ α : Fin k → d, Polynomial.C (T σ α) * polyEntry α τ -
      ∑ α : Fin k → d, polyEntry σ α * Polynomial.C (T α τ), fun w ↦ ?_⟩
  rw [Polynomial.eval_sub]
  change _ =
    (Polynomial.evalRingHom w) (∑ α : Fin k → d, Polynomial.C (T σ α) * polyEntry α τ) -
      (Polynomial.evalRingHom w) (∑ α : Fin k → d, polyEntry σ α * Polynomial.C (T α τ))
  have hc (z : ℂ) : Polynomial.evalRingHom w (Polynomial.C z) = z := Polynomial.eval_C
  have hp (a b : Fin k → d) :
      Polynomial.evalRingHom w (polyEntry a b) =
        piKronecker (fun _ : Fin k ↦ A₀ + w • A₁) a b :=
    heval a b w
  simp only [Matrix.sub_apply, Matrix.mul_apply, map_sum, map_mul, hc, hp]

private lemma commute_diag_of_commute_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d]
    {k : ℕ} {T : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hU : ∀ U : Matrix.unitaryGroup d ℂ,
      Commute T (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))))
    (V : Matrix.unitaryGroup d ℂ) (z : d → ℂ) :
    Commute T
      (piKronecker
        (fun _ : Fin k ↦ (V : Matrix d d ℂ) * diagonal z * (V : Matrix d d ℂ)ᴴ)) := by
  have hS : ∀ s : Finset d, ∀ w : d → ℂ, (∀ i ∉ s, ‖w i‖ = 1) →
      Commute T (piKronecker
        (fun _ : Fin k ↦ (V : Matrix d d ℂ) * diagonal w * (V : Matrix d d ℂ)ᴴ)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro w hw
      have hdiag : diagonal w ∈ Matrix.unitaryGroup d ℂ := by
        rw [mem_unitaryGroup_iff]; ext i j
        by_cases hij : i = j
        · subst hij
          have h1 : w i * star (w i) = 1 := by
            change w i * (starRingEnd ℂ) (w i) = 1
            rw [Complex.mul_conj', hw i (Finset.notMem_empty i)]; norm_num
          simpa [star_eq_conjTranspose, diagonal_mul_diagonal] using h1
        · simp [star_eq_conjTranspose, diagonal_apply_ne _ hij, one_apply_ne hij]
      let D : Matrix.unitaryGroup d ℂ := ⟨diagonal w, hdiag⟩
      have hconj : (V : Matrix d d ℂ) * diagonal w * (V : Matrix d d ℂ)ᴴ ∈
          Matrix.unitaryGroup d ℂ := by
        change ((V * D * star V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) ∈
          Matrix.unitaryGroup d ℂ
        exact (V * D * star V).2
      exact hU ⟨_, hconj⟩
    | @insert i₀ s hi₀ ih =>
      intro w hw; ext σ τ; rw [← sub_eq_zero, ← Matrix.sub_apply]
      let A₀ : Matrix d d ℂ :=
        (V : Matrix d d ℂ) * diagonal (Function.update w i₀ 0) * (V : Matrix d d ℂ)ᴴ
      let A₁ : Matrix d d ℂ :=
        (V : Matrix d d ℂ) * diagonal (Pi.single i₀ 1) * (V : Matrix d d ℂ)ᴴ
      have hlin (t : ℂ) :
          (V : Matrix d d ℂ) * diagonal (Function.update w i₀ t) * (V : Matrix d d ℂ)ᴴ =
            A₀ + t • A₁ := by
        have hdiag : diagonal (Function.update w i₀ t) =
            diagonal (Function.update w i₀ 0) + t • diagonal (Pi.single i₀ 1) := by
          ext a b; by_cases hab : a = b
          · subst hab; by_cases ha : a = i₀ <;> simp [ha]
          · simp [diagonal_apply_ne _ hab]
        rw [hdiag, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      obtain ⟨p, hp⟩ := exists_poly_commutator_entry T A₀ A₁ σ τ
      have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p <|
        infinite_unitCircle.mono fun t ht ↦ by
          change p.eval t = 0; rw [← hp t, ← hlin t]
          have hupd : ∀ i ∉ s, ‖Function.update w i₀ t i‖ = 1 := fun i hi ↦ by
            by_cases hia : i = i₀
            · subst hia; simpa using ht
            · rw [Function.update_of_ne hia]
              exact hw i fun h ↦ hi ((Finset.mem_insert.mp h).resolve_left hia)
          rw [(ih _ hupd).eq, sub_self, Matrix.zero_apply]
      have hz := hp (w i₀)
      rwa [hp0, Polynomial.eval_zero, ← hlin (w i₀), Function.update_eq_self] at hz
  exact hS Finset.univ z fun _ h ↦ absurd (Finset.mem_univ _) h

/-- **Weyl unitarian trick on `k`-fold tensor powers:** a matrix `T` in
`Matrix (Fin k → d) (Fin k → d) ℂ` commutes with `U^{⊗ k}` for all unitary `U` if and only if
`T` commutes with `A^{⊗ k}` for all matrices `A : Matrix d d ℂ`. -/
theorem commute_piKronecker_unitaryGroup_iff_commute_all {d : Type*} [Fintype d] [DecidableEq d]
    {k : ℕ} (T : Matrix (Fin k → d) (Fin k → d) ℂ) :
    (∀ U : Matrix.unitaryGroup d ℂ,
        Commute T (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))) ↔
      ∀ A : Matrix d d ℂ, Commute T (piKronecker (fun _ : Fin k ↦ A)) := by
  refine ⟨fun hU A ↦ ?_, fun hA U ↦ hA (U : Matrix d d ℂ)⟩
  let H₁ : Matrix d d ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
  let H₂ : Matrix d d ℂ := (-Complex.I / 2 : ℂ) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by ext i j; simp [H₁, conjTranspose_apply, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul, star_sub, star_star]
    have hs : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp
    rw [hs]; ring
  have hdecomp : A = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
    calc A i j = (1 / 2 : ℂ) * (A i j + Aᴴ i j) + (1 / 2 : ℂ) * (A i j - Aᴴ i j) := by ring
      _ = _ := by rw [← hI]; ring
  have hr_herm (r s : ℝ) :
      Commute T (piKronecker (fun _ : Fin k ↦ (r : ℂ) • H₁ + (s : ℂ) • H₂)) := by
    have hsH : ((r : ℂ) • H₁ + (s : ℂ) • H₂).IsHermitian := by
      calc ((r : ℂ) • H₁ + (s : ℂ) • H₂)ᴴ = (r : ℂ) • H₁ᴴ + (s : ℂ) • H₂ᴴ := by simp
        _ = (r : ℂ) • H₁ + (s : ℂ) • H₂ := by rw [hH₁.eq, hH₂.eq]
    have hspec := hsH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_rhs => rw [hspec]
    exact commute_diag_of_commute_unitaryGroup hU hsH.eigenvectorUnitary _
  have hinf : Set.Infinite (Set.range (Complex.ofReal : ℝ → ℂ)) :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  have hr_I (r : ℝ) :
      Commute T (piKronecker (fun _ : Fin k ↦ (r : ℂ) • H₁ + Complex.I • H₂)) := by
    ext σ τ; rw [← sub_eq_zero, ← Matrix.sub_apply]
    obtain ⟨p, hp⟩ := exists_poly_commutator_entry T ((r : ℂ) • H₁) H₂ σ τ
    have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p <|
      hinf.mono fun z hz ↦ by
        obtain ⟨s, hs⟩ := hz; change p.eval z = 0
        rw [← hs, ← hp (s : ℂ), (hr_herm r s).eq, sub_self, Matrix.zero_apply]
    have hI := hp Complex.I; rwa [hp0, Polynomial.eval_zero] at hI
  rw [hdecomp]; ext σ τ; rw [← sub_eq_zero, ← Matrix.sub_apply]
  obtain ⟨p, hp⟩ := exists_poly_commutator_entry T (Complex.I • H₂) H₁ σ τ
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p <|
    hinf.mono fun z hz ↦ by
      obtain ⟨r, hr⟩ := hz; change p.eval z = 0
      rw [← hr, ← hp (r : ℂ), add_comm (Complex.I • H₂), (hr_I r).eq, sub_self,
        Matrix.zero_apply]
  have h1 := hp 1; rwa [hp0, Polynomial.eval_zero, one_smul, add_comm] at h1

/-- **Dimension of the unitary tensor commutant:** the `ℂ`-vector-space dimension of
`Matrix.unitaryTensorCommutant k d` equals the `ℂ`-dimension of the range of the symmetric-group
tensor action `TauCeti.permTensorActionAlgHom ℂ (Fintype.card d) k`. -/
theorem finrank_unitaryTensorCommutant_eq (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    Module.finrank ℂ (unitaryTensorCommutant k d) =
      Module.finrank ℂ (TauCeti.permTensorActionAlgHom ℂ (Fintype.card d) k).range := by
  let n := Fintype.card d
  let e : d ≃ Fin n := Fintype.equivFin d
  let ek : (Fin k → d) ≃ (Fin k → Fin n) := Equiv.piCongrRight fun _ ↦ e
  let algE : Matrix (Fin k → d) (Fin k → d) ℂ ≃ₐ[ℂ]
      Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ)) :=
    (Matrix.reindexAlgEquiv ℂ ℂ ek).trans
      (LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ n k)).symm
  have hmap_pi (A : Matrix d d ℂ) :
      algE (piKronecker (fun _ : Fin k ↦ A)) =
        PiTensorProduct.map
          (fun _ : Fin k ↦ (Matrix.reindexAlgEquiv ℂ ℂ e A).mulVecLin) := by
    apply (LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ n k)).injective
    have hre : Matrix.reindexAlgEquiv ℂ ℂ ek (piKronecker (fun _ : Fin k ↦ A)) =
        (Matrix.reindexAlgEquiv ℂ ℂ e A).kroneckerPower (Fin k) := by
      ext σ τ
      simp [ek, Matrix.coe_reindexAlgEquiv, piKronecker_apply, Matrix.kroneckerPower_apply]
    change (LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ n k))
        ((LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ n k)).symm
          (Matrix.reindexAlgEquiv ℂ ℂ ek (piKronecker (fun _ : Fin k ↦ A)))) =
      (LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ n k))
        (PiTensorProduct.map (fun _ : Fin k ↦ (Matrix.reindexAlgEquiv ℂ ℂ e A).mulVecLin))
    rw [AlgEquiv.apply_symm_apply, hre]
    exact (Matrix.toMatrix_piTensorProductMap_tensorPowerBasis
      (Matrix.reindexAlgEquiv ℂ ℂ e A)).symm
  have : NeZero (k ! : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)⟩
  have hcomm_iff (T : Matrix (Fin k → d) (Fin k → d) ℂ) :
      T ∈ unitaryTensorCommutant k d ↔
        algE T ∈ (TauCeti.permTensorActionAlgHom ℂ n k).range := by
    rw [mem_unitaryTensorCommutant_iff, commute_piKronecker_unitaryGroup_iff_commute_all,
      TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute]
    constructor
    · intro hT f
      let B : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' f
      let A : Matrix d d ℂ := (Matrix.reindexAlgEquiv ℂ ℂ e).symm B
      have hB : B.mulVecLin = f := Matrix.toLin'_toMatrix' f
      have hAB : Matrix.reindexAlgEquiv ℂ ℂ e A = B := AlgEquiv.apply_symm_apply _ B
      have hc := congrArg algE (hT A).eq
      simp only [map_mul, hmap_pi, hAB, hB] at hc; exact hc
    · intro hT A
      have hc := (hT (Matrix.reindexAlgEquiv ℂ ℂ e A).mulVecLin).eq
      rw [← hmap_pi A, ← map_mul, ← map_mul] at hc; exact algE.injective hc
  let eSub : unitaryTensorCommutant k d ≃ₗ[ℂ]
      (TauCeti.permTensorActionAlgHom ℂ n k).range :=
    { toFun x := ⟨algE x.1, (hcomm_iff x.1).mp x.2⟩
      invFun y := ⟨algE.symm y.1, (hcomm_iff (algE.symm y.1)).mpr (by simp)⟩
      left_inv x := Subtype.ext (algE.symm_apply_apply x.1)
      right_inv y := Subtype.ext (algE.apply_symm_apply y.1)
      map_add' x y := Subtype.ext (map_add algE x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul algE c x.1) }
  exact eSub.finrank_eq

/-- **Haar frame potential in high dimension (`k ≤ |d|`):** when `k ≤ Fintype.card d`, the
`k`-th Haar frame potential equals `k !`. -/
theorem haarFramePotential_eq_factorial {k : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (hk : k ≤ Fintype.card d) :
    haarFramePotential k d = (k ! : ℝ) := by
  rw [haarFramePotential_eq_finrank_commutant, finrank_unitaryTensorCommutant_eq]
  have hinj : Function.Injective (TauCeti.permTensorActionAlgHom ℂ (Fintype.card d) k) :=
    TauCeti.permTensorActionAlgHom_injective_of_le hk
  have hfr : Module.finrank ℂ (TauCeti.permTensorActionAlgHom ℂ (Fintype.card d) k).range =
      Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) := by
    change Module.finrank ℂ
      (LinearMap.range (TauCeti.permTensorActionAlgHom ℂ (Fintype.card d) k).toLinearMap) = _
    exact LinearMap.finrank_range_of_inj hinj
  have hcard : Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) = k ! := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin k)) ℂ),
      Fintype.card_perm, Fintype.card_fin]
  rw [hfr, hcard]

/-- For any nonempty finite index set `d`, the first Haar frame potential equals `1`. -/
theorem haarFramePotential_one (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    haarFramePotential 1 d = 1 := by
  simpa using haarFramePotential_eq_factorial (d := d) (Nat.succ_le_of_lt Fintype.card_pos)

/-- Whenever `2 ≤ Fintype.card d`, the second Haar frame potential equals `2`. -/
theorem haarFramePotential_two {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) :
    haarFramePotential 2 d = 2 := by
  simpa [Nat.factorial] using haarFramePotential_eq_factorial (d := d) hd

/-- Whenever `3 ≤ Fintype.card d`, the third Haar frame potential equals `6`. -/
theorem haarFramePotential_three {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 3 ≤ Fintype.card d) :
    haarFramePotential 3 d = 6 := by
  simpa [Nat.factorial] using haarFramePotential_eq_factorial (d := d) hd

end WeylAndHighDim

end Matrix
