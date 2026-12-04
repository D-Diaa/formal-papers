module

public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimateCore1

/-!
# Zero and Multiplicity Estimates on Products of Additive and Multiplicative Groups

This module formalizes invariant differential operators, character lattices, and multiplicity
estimates on commutative algebraic groups of the form `G_a × G_m^n`:

1. **Invariant differential operators**: The additive derivation `∂/∂X₀` on `G_a`, the Euler
   derivations `Xᵢ ∂/∂Xᵢ` on `G_m^n`, directional derivations along a tangent vector `w` (in
   particular along the tangent space of a linear form `Λ = ∑ bᵢ zᵢ`), their pairwise
   commutativity, translation invariance under the group action, and multidegree preservation.
2. **Character lattices and algebraic subgroups**: Multiplicative characters `χ_m(α) = ∏ αᵢ^{mᵢ}`,
   algebraic subgroups cut out by character lattices, and avoidance of proper algebraic subgroups
   up to a multidegree bound `D`.
3. **Algebraic multiplicity and subgroup zero estimates**: Purely algebraic annihilation bounds
   over any field of characteristic zero, bounding both the order of vanishing at a single point
   along a non-degenerate tangent vector (`single_point_multiplicity_estimate`) and the number of
   zeros along a cyclic subgroup avoiding proper algebraic subgroups (`subgroup_zero_estimate`).
4. **Joint subgroup-multiplicity estimate**: Via Rolle's theorem on real exponential polynomials,
   a joint bound `S * T < (D₀ + 1) * ∏ (Dᵢ + 1)` on `S` subgroup points with multiplicity `T`
   (`subgroup_multiplicity_estimate_real`).
5. **Liouville lower bounds**: Combining the zero and multiplicity estimates with the Weil height
   and Liouville inequality from `WeilHeightSiegel`.
-/

@[expose] public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate

open MvPolynomial Polynomial
open scoped BigOperators

/-! ## Section 1: Coordinate Ring of `G_a × G_m^n` and Group Translations -/

/-- **Cyclic Subgroup Zero Estimate on `G_a × G_m^n`**:
Over any field `K` of characteristic zero, if `P ∈ K[X₀, X₁, ..., Xₙ]` is a nonzero polynomial
with `deg_{X₀} P ≤ D₀` and `deg_{Xᵢ} P ≤ Dᵢ`, `t₀ ≠ 0`, and `α ∈ (Kˣ)^n` avoids proper algebraic
subgroups of `G_m^n` up to `D`, then there exists `s < (D₀ + 1) * ∏ (Dᵢ + 1)` such that
`P(s · t₀, α₁^s, ..., αₙ^s) ≠ 0`. -/
theorem subgroup_zero_estimate {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (D₀ : ℕ) (D : Fin n → ℕ) (P : GroupPoly n K) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (t₀ : K) (ht₀ : t₀ ≠ 0) (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (hAvoid : AvoidsProperSubgroups D α) :
    ∃ s < (D₀ + 1) * ∏ i : Fin n, (D i + 1),
      evalPoint ((s : K) * t₀) (fun i => (α i) ^ s) P ≠ 0 := by
  by_contra h
  push Not at h
  let γ : (Fin n → ℕ) → K := fun e => ∏ i : Fin n, (α i) ^ (e i)
  let u : ℕ → K := fun s => evalPoint ((s : K) * t₀) (fun i => (α i) ^ s) P
  let u_e : (Fin n → ℕ) → ℕ → K := fun e s => (coeffPoly P e).eval ((s : K) * t₀) * (γ e) ^ s
  have hu_eq : ∀ s, u s = ∑ e ∈ degreeBox D, u_e e s := by
    intro s
    simp only [u, u_e, γ, evalPoint_eq_sum_coeffPoly hD]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hdeg : ∀ e : Fin n → ℕ, (coeffPoly P e).natDegree ≤ D₀ := by
    intro e
    unfold coeffPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by
      have := Finset.mem_range.mp hk
      omega)
  have hcard : (degreeBox D).card = ∏ i : Fin n, (D i + 1) := by
    simp [degreeBox]
  have hact_zero : ∀ (f : Polynomial K) (k : ℕ), polyShiftAct f (fun _ => 0) k = 0 := by
    intro f k
    simp [polyShiftAct]
  let R : Polynomial K := ∏ e ∈ degreeBox D, (Polynomial.X - Polynomial.C (γ e)) ^ (D₀ + 1)
  have hR_monic : R.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun e _ => (Polynomial.monic_X_sub_C _).pow _
  have hR_deg : R.natDegree = (D₀ + 1) * ∏ i : Fin n, (D i + 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun e _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp [Polynomial.natDegree_pow, hcard, mul_comm]
  have hR_ann : ∀ k, polyShiftAct R u k = 0 := by
    intro k
    have hu_fun : u = fun s => ∑ e ∈ degreeBox D, u_e e s := funext hu_eq
    rw [hu_fun, polyShiftAct_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hsplit : R = (∏ e' ∈ (degreeBox D).erase e, (Polynomial.X - Polynomial.C (γ e')) ^ (D₀
        + 1)) *
        (Polynomial.X - Polynomial.C (γ e)) ^ (D₀ + 1) :=
      (Finset.prod_erase_mul (degreeBox D) (fun e' => (Polynomial.X - Polynomial.C (γ e')) ^ (D₀
          + 1)) he).symm
    rw [hsplit, polyShiftAct_mul]
    have hinner : polyShiftAct ((Polynomial.X - Polynomial.C (γ e)) ^ (D₀ + 1)) (u_e e)
        = fun _ => 0 :=
      funext fun m => polyShiftAct_geomPoly_pow_eq_zero t₀ (γ e) (hdeg e) m
    rw [hinner, hact_zero]
  have hu_all : ∀ s, u s = 0 :=
    seq_eq_zero_of_monic_polyShiftAct_eq_zero hR_monic hR_ann (fun k hk => h k (hR_deg ▸ hk))
  have hcoeff_zero : ∀ e₀ ∈ degreeBox D, coeffPoly P e₀ = 0 := by
    intro e₀ he₀
    let R₀ : Polynomial K :=
      ∏ e ∈ (degreeBox D).erase e₀, (Polynomial.X - Polynomial.C (γ e)) ^ (D₀ + 1)
    have hR₀_ann : ∀ k, polyShiftAct R₀ (u_e e₀) k = 0 := by
      intro k
      have h0 : polyShiftAct R₀ u k = 0 := by
        have : u = fun _ => 0 := funext hu_all
        rw [this, hact_zero]
      have hu_fun : u = fun s => ∑ e ∈ degreeBox D, u_e e s := funext hu_eq
      rw [hu_fun, polyShiftAct_sum] at h0
      have hsum : ∑ e ∈ degreeBox D, polyShiftAct R₀ (u_e e) k = polyShiftAct R₀ (u_e e₀) k := by
        refine Finset.sum_eq_single e₀ (fun e he hne => ?_) (fun hnot => absurd he₀ hnot)
        have he_erase : e ∈ (degreeBox D).erase e₀ := Finset.mem_erase.mpr ⟨hne, he⟩
        have hsplit : R₀ = (∏ e' ∈ ((degreeBox D).erase e₀).erase e,
            (Polynomial.X - Polynomial.C (γ e')) ^ (D₀ + 1)) *
            (Polynomial.X - Polynomial.C (γ e)) ^ (D₀ + 1) :=
          (Finset.prod_erase_mul ((degreeBox D).erase e₀)
            (fun e' => (Polynomial.X - Polynomial.C (γ e')) ^ (D₀ + 1)) he_erase).symm
        rw [hsplit, polyShiftAct_mul]
        have hinner : polyShiftAct ((Polynomial.X - Polynomial.C (γ e)) ^ (D₀ + 1)) (u_e e)
            = fun _ => 0 :=
          funext fun m => polyShiftAct_geomPoly_pow_eq_zero t₀ (γ e) (hdeg e) m
        rw [hinner, hact_zero]
      rw [← hsum]
      exact h0
    have hγ₀ : γ e₀ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hα i)
    have hinj := monomial_eval_injOn_of_avoidsProperSubgroups hα hAvoid
    have hR₀_eval : R₀.eval (γ e₀) ≠ 0 := by
      simp only [R₀, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun e he => ?_
      have ⟨hne, he_box⟩ := Finset.mem_erase.mp he
      refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
      intro heq
      exact hne (hinj he_box he₀ heq.symm)
    exact coeffPoly_eq_zero_of_polyShiftAct_geomPoly ht₀ hγ₀ hR₀_eval hR₀_ann
  exact hP ((coeffPoly_eq_zero_iff hD).mpr hcoeff_zero)

/-! ## Section 6: Real Exponential Polynomials and Joint Subgroup-Multiplicity Estimate -/

/-- A real exponential polynomial `t ↦ ∑_{i ∈ S} Pᵢ(t) exp(λᵢ t)`. -/
noncomputable def expPoly {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℝ) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, (P i).eval t * Real.exp (lam i * t)

/-- A real function `f` vanishes to derivative order at least `m` at `t` if `f^{(k)}(t) = 0` for
all `0 ≤ k < m`. -/
def HasDerivZeroOrder (f : ℝ → ℝ) (t : ℝ) (m : ℕ) : Prop :=
  ∀ k < m, (deriv^[k] f) t = 0

/-- A real function `f` vanishes on a finite set `Z` with multiplicity assignment `m : ℝ → ℕ`. -/
def TotalZeroMult (f : ℝ → ℝ) (Z : Finset ℝ) (m : ℝ → ℕ) : Prop :=
  ∀ x ∈ Z, HasDerivZeroOrder f x (m x)

/-- Differentiability of a real exponential polynomial. -/
lemma differentiable_expPoly {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℝ) (lam : ι → ℝ) :
    Differentiable ℝ (expPoly S P lam) := by
  unfold expPoly
  refine Differentiable.fun_sum fun i _ => Differentiable.mul ?_ ?_
  · simp only [Polynomial.eval_eq_sum_range]
    exact Differentiable.fun_sum fun k _ =>
      (differentiable_const _).mul (differentiable_id.pow k)
  · exact Real.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)

/-- The derivative of an exponential polynomial is again an exponential polynomial with
coefficient polynomials transformed by `shiftDeriv 1 (lam i)`. -/
lemma deriv_expPoly {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℝ) (lam : ι → ℝ) :
    deriv (expPoly S P lam) = expPoly S (fun i => shiftDeriv 1 (lam i) (P i)) lam := by
  funext t
  have hpoly : ∀ (Q : Polynomial ℝ), HasDerivAt (fun x => Q.eval x) (Q.derivative.eval t) t := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa [Polynomial.eval_add, Polynomial.derivative_add] using hp.fun_add hq
    | monomial n a =>
      simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
        (hasDerivAt_pow n t).const_mul a
  have hsum : HasDerivAt (expPoly S P lam)
      (expPoly S (fun i => shiftDeriv 1 (lam i) (P i)) lam t) t := by
    unfold expPoly
    apply HasDerivAt.fun_sum
    intro i _
    have h1 := hpoly (P i)
    have h2 : HasDerivAt (fun x => Real.exp (lam i * x))
        (Real.exp (lam i * t) * (lam i * 1)) t :=
      ((hasDerivAt_id t).const_mul (lam i)).exp
    convert h1.mul h2 using 1
    simp [shiftDeriv]
    ring
  exact hsum.deriv

/-- The `k`-th derivative of an exponential polynomial. -/
lemma iterate_deriv_expPoly {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℝ) (lam : ι → ℝ) (k : ℕ) :
    deriv^[k] (expPoly S P lam) =
      expPoly S (fun i => (shiftDeriv 1 (lam i))^[k] (P i)) lam := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, deriv_expPoly]

/-- Multiplying by `exp(c · t)` preserves vanishing orders at every point. -/
lemma totalZeroMult_mul_exp {f : ℝ → ℝ} {Z : Finset ℝ} {m : ℝ → ℕ}
    (hf : ∀ k, Differentiable ℝ (deriv^[k] f)) (c : ℝ)
    (hZ : TotalZeroMult f Z m) :
    TotalZeroMult (fun t => f t * Real.exp (c * t)) Z m := by
  have hmain : ∀ (k : ℕ) (f : ℝ → ℝ), (∀ j, Differentiable ℝ (deriv^[j] f)) →
      ∀ x : ℝ, (∀ j ≤ k, (deriv^[j] f) x = 0) →
      (deriv^[k] (fun t => f t * Real.exp (c * t))) x = 0 := by
    intro k
    induction k with
    | zero =>
      intro f _ x hx
      have h0 : f x = 0 := hx 0 le_rfl
      simp [h0]
    | succ k ih =>
      intro f hf x hx
      rw [Function.iterate_succ_apply]
      have hderiv : deriv (fun t => f t * Real.exp (c * t)) =
          fun t => (deriv f t + c * f t) * Real.exp (c * t) := by
        ext t
        have h1 : HasDerivAt f (deriv f t) t := (hf 0 t).hasDerivAt
        have h2 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * (c * 1)) t :=
          ((hasDerivAt_id t).const_mul c).exp
        have h3 : HasDerivAt (fun t => f t * Real.exp (c * t))
            (deriv f t * Real.exp (c * t) + f t * (Real.exp (c * t) * (c * 1))) t := h1.mul h2
        rw [h3.deriv]
        ring
      rw [hderiv]
      have hiter : ∀ j, deriv^[j] (fun t => deriv f t + c * f t) =
          fun t => deriv^[j + 1] f t + c * deriv^[j] f t := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [Function.iterate_succ_apply', ihj]
          ext t
          have h1 : HasDerivAt (deriv^[j + 1] f) (deriv (deriv^[j + 1] f) t) t :=
            (hf (j + 1) t).hasDerivAt
          have h2 : HasDerivAt (fun t => c * deriv^[j] f t) (c * deriv (deriv^[j] f) t) t :=
            ((hf j t).hasDerivAt).const_mul c
          have h3 : HasDerivAt (fun t => deriv^[j + 1] f t + c * deriv^[j] f t)
              (deriv (deriv^[j + 1] f) t + c * deriv (deriv^[j] f) t) t := h1.add h2
          rw [h3.deriv]
          simp only [Function.iterate_succ_apply']
      apply ih (fun t => deriv f t + c * f t)
      · intro j
        rw [hiter j]
        exact (hf (j + 1)).add ((hf j).const_mul c)
      · intro j hj
        rw [hiter j]
        simp [hx (j + 1) (by omega), hx j (by omega)]
  intro x hx k hk
  exact hmain k f hf x (fun j hj => hZ x hx j (lt_of_le_of_lt hj hk))

/-- Rolle's theorem for total zero multiplicity: differentiating a smooth real function reduces
the total multiplicity of zeros on a finite set by at most `1`. -/
lemma rolle_totalZeroMult_deriv {f : ℝ → ℝ} {Z : Finset ℝ} {m : ℝ → ℕ}
    (hf : ∀ k, Differentiable ℝ (deriv^[k] f))
    (hZ : TotalZeroMult f Z m) (hpos : 0 < ∑ x ∈ Z, m x) :
    ∃ (Z' : Finset ℝ) (m' : ℝ → ℕ),
      TotalZeroMult (deriv f) Z' m' ∧ (∑ x ∈ Z, m x) - 1 ≤ ∑ x ∈ Z', m' x := by
  classical
  set Z₀ : Finset ℝ := Z.filter (fun x => 0 < m x)
  have hsum_eq : ∑ x ∈ Z, m x = ∑ x ∈ Z₀, m x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with h
    · rfl
    · omega
  have hZ₀_pos : 0 < Z₀.card := by
    by_contra h
    push Not at h
    have hZ₀_empty : Z₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
    rw [hsum_eq, hZ₀_empty, Finset.sum_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  set r : ℕ := Z₀.card
  set e : Fin r ↪o ℝ := Z₀.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin r, e j ∈ Z₀ := fun j => Finset.orderEmbOfFin_mem Z₀ rfl j
  have hf_zero : ∀ j : Fin r, f (e j) = 0 := fun j => by
    have hj := he_mem j
    rw [Finset.mem_filter] at hj
    have h0 := hZ (e j) hj.1 0 hj.2
    simpa using h0
  have hrolle : ∀ j : Fin (r - 1),
      ∃ c ∈ Set.Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩), deriv f c = 0 := by
    intro j
    have hab : e ⟨j.1, by omega⟩ < e ⟨j.1 + 1, by omega⟩ :=
      e.strictMono (by simp [Fin.lt_def])
    have hfc : ContinuousOn f (Set.Icc (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩)) :=
      (hf 0).continuous.continuousOn
    have hfI : f (e ⟨j.1, by omega⟩) = f (e ⟨j.1 + 1, by omega⟩) := by
      rw [hf_zero, hf_zero]
    exact exists_deriv_eq_zero hab hfc hfI
  choose c hc_mem hc_deriv using hrolle
  have hc_strictMono : StrictMono c := by
    intro j₁ j₂ hj
    have h1 : c j₁ < e ⟨j₁.1 + 1, by omega⟩ := (hc_mem j₁).2
    have h2 : e ⟨j₁.1 + 1, by omega⟩ ≤ e ⟨j₂.1, by omega⟩ :=
      e.monotone (by simp [Fin.le_def]; omega)
    have h3 : e ⟨j₂.1, by omega⟩ < c j₂ := (hc_mem j₂).1
    linarith
  have hc_not_mem : ∀ j : Fin (r - 1), c j ∉ Z₀ := by
    intro j hmem
    have hmem' : c j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin Z₀ rfl]
      exact hmem
    rcases hmem' with ⟨k, hk⟩
    have h1 : e ⟨j.1, by omega⟩ < e k := hk.symm ▸ (hc_mem j).1
    have h2 : e k < e ⟨j.1 + 1, by omega⟩ := hk.symm ▸ (hc_mem j).2
    have hk1 : (⟨j.1, by omega⟩ : Fin r) < k := e.strictMono.lt_iff_lt.mp h1
    have hk2 : k < (⟨j.1 + 1, by omega⟩ : Fin r) := e.strictMono.lt_iff_lt.mp h2
    simp only [Fin.lt_def] at hk1 hk2
    omega
  set R : Finset ℝ := Finset.univ.image c
  have hdisj : Disjoint Z₀ R := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hc_not_mem j
  have hR_card : R.card = r - 1 := by
    rw [Finset.card_image_of_injective _ hc_strictMono.injective, Finset.card_univ,
        Fintype.card_fin]
  refine ⟨Z₀ ∪ R, fun x => if x ∈ Z₀ then m x - 1 else 1, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx₀ | hxR
    · simp only [hx₀, ↓reduceIte]
      intro k hk
      rw [← Function.iterate_succ_apply deriv k f]
      exact hZ x (Finset.mem_filter.mp hx₀).1 (k + 1) (by omega)
    · have hx₀ : x ∉ Z₀ := Finset.disjoint_right.mp hdisj hxR
      simp only [hx₀, ↓reduceIte]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rcases Finset.mem_image.mp hxR with ⟨j, _, rfl⟩
      simpa using hc_deriv j
  · rw [hsum_eq, Finset.sum_union hdisj]
    have hsum_Z₀ : ∑ x ∈ Z₀, (if x ∈ Z₀ then m x - 1 else 1) = ∑ x ∈ Z₀, (m x - 1) :=
      Finset.sum_congr rfl (fun x hx => ite_eq_left hx)
    have hsum_R : ∑ x ∈ R, (if x ∈ Z₀ then m x - 1 else 1) = r - 1 := by
      rw [Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.disjoint_right.mp hdisj hx))]
      simp [hR_card]
    rw [hsum_Z₀, hsum_R]
    have hsum_split : ∑ x ∈ Z₀, m x = (∑ x ∈ Z₀, (m x - 1)) + r := by
      have h1 : ∑ x ∈ Z₀, m x = ∑ x ∈ Z₀, ((m x - 1) + 1) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hx' : 0 < m x := (Finset.mem_filter.mp hx).2
        omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega

/-- A nonzero real polynomial of degree `≤ D₀` has total zero multiplicity at most `D₀`. -/
lemma poly_totalZeroMult_le_natDegree (Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (Z : Finset ℝ) (m : ℝ → ℕ) (hZ : TotalZeroMult (fun t => Q.eval t) Z m) :
    ∑ x ∈ Z, m x ≤ Q.natDegree := by
  have hderiv : ∀ (P : Polynomial ℝ) (x : ℝ),
      HasDerivAt (fun t => P.eval t) ((Polynomial.derivative P).eval x) x := by
    intro P x
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      convert hp.add hq using 1
      · ext t
        simp [Polynomial.eval_add]
      · simp [Polynomial.derivative_add]
    | monomial n a =>
      have h1 : HasDerivAt (fun t : ℝ => a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
        (hasDerivAt_pow n x).const_mul a
      convert h1 using 1
      · ext t
        simp [Polynomial.eval_monomial]
      · simp [Polynomial.eval_monomial, Polynomial.derivative_monomial]
        ring
  have hderiv_eq : ∀ (P : Polynomial ℝ),
      deriv (fun t => P.eval t) = fun t => (Polynomial.derivative P).eval t := fun P => by
    ext x
    exact (hderiv P x).deriv
  have hiter : ∀ (P : Polynomial ℝ) (k : ℕ),
      deriv^[k] (fun t => P.eval t) = fun t => (Polynomial.derivative^[k] P).eval t := by
    intro P k
    induction k generalizing P with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply]
      rw [hderiv_eq, ih]
  have hdiff : ∀ (P : Polynomial ℝ) (k : ℕ),
      Differentiable ℝ (deriv^[k] (fun t => P.eval t)) := by
    intro P k
    rw [hiter]
    intro x
    exact (hderiv _ x).differentiableAt
  suffices ∀ d (Q : Polynomial ℝ), Q ≠ 0 → Q.natDegree ≤ d →
      ∀ (Z : Finset ℝ) (m : ℝ → ℕ), TotalZeroMult (fun t => Q.eval t) Z m →
      ∑ x ∈ Z, m x ≤ d from
    this Q.natDegree Q hQ le_rfl Z m hZ
  intro d
  induction d with
  | zero =>
    intro Q hQ hd Z m hZ
    have hd0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    by_contra h
    have hpos : 0 < ∑ x ∈ Z, m x := by omega
    obtain ⟨x, hxZ, hmx⟩ : ∃ x ∈ Z, 0 < m x := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ x ∈ Z, m x = 0 :=
        Finset.sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hall x hx))
      omega
    have h0 : Q.eval x = 0 := hZ x hxZ 0 hmx
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at h0 hQ
    simp only [Polynomial.eval_C] at h0
    exact hQ (by rw [h0, map_zero])
  | succ d ih =>
    intro Q hQ hd Z m hZ
    by_cases hle_d : Q.natDegree ≤ d
    · exact (ih Q hQ hle_d Z m hZ).trans (Nat.le_succ d)
    · have hd1 : Q.natDegree = d + 1 := by omega
      by_cases hpos : 0 < ∑ x ∈ Z, m x
      · obtain ⟨Z', m', hZ', hle⟩ := rolle_totalZeroMult_deriv (hdiff Q) hZ hpos
        rw [hderiv_eq] at hZ'
        have hQ' : Polynomial.derivative Q ≠ 0 := by
          intro h0
          have hcoeff := congr_arg (fun P : Polynomial ℝ => P.coeff d) h0
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
          have hne : Q.coeff (d + 1) ≠ 0 := by
            rw [← hd1]
            exact Polynomial.leadingCoeff_ne_zero.mpr hQ
          have hcast : ((d : ℝ) + 1) ≠ 0 := by positivity
          exact mul_ne_zero hne hcast hcoeff
        have hd' : (Polynomial.derivative Q).natDegree ≤ d := by
          have := Polynomial.natDegree_derivative_le Q
          omega
        have hrec := ih (Polynomial.derivative Q) hQ' hd' Z' m' hZ'
        omega
      · omega


private lemma shiftDeriv_one_eq (c : ℝ) (Q : Polynomial ℝ) :
    shiftDeriv 1 c Q = Q.derivative + Polynomial.C c * Q := by
  dsimp [shiftDeriv]
  simp

private lemma shiftDeriv_one_natDegree_le (c : ℝ) (Q : Polynomial ℝ) :
    (shiftDeriv 1 c Q).natDegree ≤ Q.natDegree := by
  rw [shiftDeriv_one_eq]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le _ _))
      (Polynomial.natDegree_C_mul_le c Q))

private lemma iterate_shiftDeriv_one_natDegree_le (c : ℝ) (k : ℕ) (Q : Polynomial ℝ) :
    ((shiftDeriv 1 c)^[k] Q).natDegree ≤ Q.natDegree := by
  induction k generalizing Q with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (shiftDeriv_one_natDegree_le c Q)

private lemma shiftDeriv_one_ne_zero {c : ℝ} (hc : c ≠ 0) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    shiftDeriv 1 c Q ≠ 0 := by
  intro h
  have hcoeff : (shiftDeriv 1 c Q).coeff Q.natDegree = 0 := by rw [h]; simp
  rw [shiftDeriv_one_eq, Polynomial.coeff_add, Polynomial.coeff_derivative,
    Polynomial.coeff_C_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self Q.natDegree)] at hcoeff
  simp only [zero_mul, zero_add] at hcoeff
  have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  exact mul_ne_zero hc hlc hcoeff

private lemma iterate_shiftDeriv_one_ne_zero {c : ℝ} (hc : c ≠ 0) (k : ℕ)
    {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    (shiftDeriv 1 c)^[k] Q ≠ 0 := by
  induction k generalizing Q with
  | zero => exact hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (shiftDeriv_one_ne_zero hc hQ)

private lemma iterate_shiftDeriv_one_zero_eq_zero (k : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree < k) :
    (shiftDeriv 1 0)^[k] Q = 0 := by
  induction k generalizing Q with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply, shiftDeriv_one_eq]
    simp only [map_zero, zero_mul, add_zero]
    by_cases h0 : Q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      clear ih hQ h0 Q
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, shiftDeriv_one_eq]
        simp [ihk]
    · apply ih
      have hd : Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le Q
      omega

private lemma rolle_iterate {f : ℝ → ℝ} (hf : ∀ k, Differentiable ℝ (deriv^[k] f))
    (r : ℕ) (Z : Finset ℝ) (m : ℝ → ℕ)
    (hZ : TotalZeroMult f Z m) (hr : r ≤ ∑ x ∈ Z, m x) :
    ∃ (Z' : Finset ℝ) (m' : ℝ → ℕ),
      TotalZeroMult (deriv^[r] f) Z' m' ∧ (∑ x ∈ Z, m x) - r ≤ ∑ x ∈ Z', m' x := by
  induction r with
  | zero => exact ⟨Z, m, hZ, by simp⟩
  | succ r ih =>
    obtain ⟨Z₁, m₁, hZ₁, hsum₁⟩ := ih (Nat.le_of_succ_le hr)
    have hpos : 0 < ∑ x ∈ Z₁, m₁ x := by omega
    have hf_r : ∀ k, Differentiable ℝ (deriv^[k] (deriv^[r] f)) := by
      intro k
      rw [← Function.iterate_add_apply]
      exact hf (k + r)
    obtain ⟨Z', m', hZ', hsum'⟩ := rolle_totalZeroMult_deriv hf_r hZ₁ hpos
    refine ⟨Z', m', ?_, by omega⟩
    rwa [Function.iterate_succ_apply']

private lemma differentiable_iterate_expPoly {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℝ) (lam : ι → ℝ) (k : ℕ) :
    Differentiable ℝ (deriv^[k] (expPoly S P lam)) := by
  rw [iterate_deriv_expPoly]
  exact differentiable_expPoly S _ lam

private lemma expPoly_mul_exp {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℝ) (lam : ι → ℝ) (c : ℝ) :
    (fun t => expPoly S P lam t * Real.exp (c * t)) =
      expPoly S P (fun i => lam i + c) := by
  ext t
  simp only [expPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_assoc, ← Real.exp_add, ← add_mul]

/-- **Pólya-Tijdeman Zero Bound for Real Exponential Polynomials**:
A nonzero real exponential polynomial `∑_{i ∈ S} Pᵢ(t) exp(λᵢ t)` with distinct real exponents
`λᵢ` and `deg Pᵢ ≤ D₀` has total real zero multiplicity strictly less than `|S| · (D₀ + 1)`. -/
lemma expPoly_totalZeroMult_lt {ι : Type*}
    (S : Finset ι) (P : ι → Polynomial ℝ) (lam : ι → ℝ) (D₀ : ℕ)
    (hlam : Set.InjOn lam S)
    (hdeg : ∀ i ∈ S, (P i).natDegree ≤ D₀)
    (hne : ∃ i ∈ S, P i ≠ 0)
    (Z : Finset ℝ) (m : ℝ → ℕ)
    (hZ : TotalZeroMult (expPoly S P lam) Z m) :
    ∑ x ∈ Z, m x < S.card * (D₀ + 1) := by
  classical
  suffices ∀ n : ℕ, ∀ (S : Finset ι) (P : ι → Polynomial ℝ) (lam : ι → ℝ),
      S.card = n →
      Set.InjOn lam S →
      (∀ i ∈ S, (P i).natDegree ≤ D₀) →
      (∃ i ∈ S, P i ≠ 0) →
      ∀ (Z : Finset ℝ) (m : ℝ → ℕ),
        TotalZeroMult (expPoly S P lam) Z m →
        ∑ x ∈ Z, m x < S.card * (D₀ + 1) by
    exact this S.card S P lam rfl hlam hdeg hne Z m hZ
  intro n
  induction n with
  | zero =>
    intro S P lam hcard _ _ ⟨i, hi, _⟩
    have : S.Nonempty := ⟨i, hi⟩
    have : 0 < S.card := Finset.card_pos.mpr this
    omega
  | succ n ih =>
    intro S P lam hcard hlam hdeg ⟨i₀, hi₀S, hPi₀⟩ Z m hZ
    by_cases hother : ∃ j ∈ S.erase i₀, P j ≠ 0
    · by_cases hsmall : ∑ x ∈ Z, m x < D₀ + 1
      · have : 1 ≤ S.card := by omega
        calc ∑ x ∈ Z, m x < D₀ + 1 := hsmall
          _ = 1 * (D₀ + 1) := (one_mul _).symm
          _ ≤ S.card * (D₀ + 1) := Nat.mul_le_mul_right _ this
      · push Not at hsmall
        let lam' : ι → ℝ := fun i => lam i + (-lam i₀)
        have hZ' : TotalZeroMult (expPoly S P lam') Z m := by
          rw [← expPoly_mul_exp]
          exact totalZeroMult_mul_exp (differentiable_iterate_expPoly S P lam) (-lam i₀) hZ
        obtain ⟨Z', m', hZ_deriv, hsum'⟩ :=
          rolle_iterate (differentiable_iterate_expPoly S P lam') (D₀ + 1) Z m hZ' hsmall
        rw [iterate_deriv_expPoly] at hZ_deriv
        let Q : ι → Polynomial ℝ := fun i => (shiftDeriv 1 (lam' i))^[D₀ + 1] (P i)
        have hQi₀ : Q i₀ = 0 := by
          dsimp only [Q, lam']
          rw [add_neg_cancel]
          exact iterate_shiftDeriv_one_zero_eq_zero (D₀
              + 1) (P i₀) (Nat.lt_succ_of_le (hdeg i₀ hi₀S))
        have hexp_eq : expPoly S Q lam' = expPoly (S.erase i₀) Q lam' := by
          ext t
          simp only [expPoly]
          rw [← Finset.add_sum_erase S _ hi₀S, hQi₀]
          simp
        rw [hexp_eq] at hZ_deriv
        have hcard' : (S.erase i₀).card = n := by
          rw [Finset.card_erase_of_mem hi₀S, hcard]
          omega
        have hlam' : Set.InjOn lam' (S.erase i₀) := by
          intro a ha b hb hab
          have haS : a ∈ (S : Set ι) := Finset.mem_of_mem_erase ha
          have hbS : b ∈ (S : Set ι) := Finset.mem_of_mem_erase hb
          exact hlam haS hbS (add_right_cancel hab)
        have hdeg' : ∀ i ∈ S.erase i₀, (Q i).natDegree ≤ D₀ := by
          intro i hi
          exact (iterate_shiftDeriv_one_natDegree_le _ _ _).trans
            (hdeg i (Finset.mem_of_mem_erase hi))
        have hne' : ∃ j ∈ S.erase i₀, Q j ≠ 0 := by
          obtain ⟨j, hj, hPj⟩ := hother
          refine ⟨j, hj, ?_⟩
          have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          have hjS : j ∈ S := Finset.mem_of_mem_erase hj
          have hlam'j : lam' j ≠ 0 := by
            intro h0
            have : lam j = lam i₀ := by
              dsimp only [lam'] at h0
              linarith
            exact hjne (hlam hjS hi₀S this)
          exact iterate_shiftDeriv_one_ne_zero hlam'j (D₀ + 1) hPj
        have hlt := ih (S.erase i₀) Q lam' hcard' hlam' hdeg' hne' Z' m' hZ_deriv
        rw [hcard'] at hlt
        rw [hcard]
        have : (n + 1) * (D₀ + 1) = n * (D₀ + 1) + (D₀ + 1) := by ring
        omega
    · push Not at hother
      have hmul : (fun t => expPoly S P lam t * Real.exp ((-lam i₀) * t)) =
          fun t => (P i₀).eval t := by
        ext t
        rw [expPoly, ← Finset.add_sum_erase S _ hi₀S]
        have hsum0 : ∑ i ∈ S.erase i₀, (P i).eval t * Real.exp (lam i * t) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hother i hi]
          simp
        rw [hsum0, add_zero, mul_assoc, ← Real.exp_add]
        have : lam i₀ * t + -lam i₀ * t = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      have hZ_poly : TotalZeroMult (fun t => (P i₀).eval t) Z m := by
        rw [← hmul]
        exact totalZeroMult_mul_exp (differentiable_iterate_expPoly S P lam) (-lam i₀) hZ
      have hle := poly_totalZeroMult_le_natDegree (P i₀) hPi₀ Z m hZ_poly
      have hdeg0 := hdeg i₀ hi₀S
      have hcard_pos : 1 ≤ S.card := by omega
      calc ∑ x ∈ Z, m x ≤ (P i₀).natDegree := hle
        _ ≤ D₀ := hdeg0
        _ < 1 * (D₀ + 1) := by omega
        _ ≤ S.card * (D₀ + 1) := Nat.mul_le_mul_right _ hcard_pos

/-- Evaluation of the `k`-th derivative of the exponential polynomial associated to `P` agrees
with `(D_w^k P)(t, exp(t w₁), ..., exp(t wₙ))`. -/
lemma iterate_deriv_expPoly_eq_evalPoint {n : ℕ}
    {D : Fin n → ℕ} {P : GroupPoly n ℝ}
    (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (w : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    (deriv^[k] (expPoly (degreeBox D) (coeffPoly P) (fun e => ∑ i, w i * (e i : ℝ)))) t =
      evalPoint t (fun i => Real.exp (t * w i)) ((tangentDeriv 1 w)^[k] P) := by
  rw [iterate_deriv_expPoly, evalPoint_iterate_tangentDeriv hD]
  simp only [expPoly]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- **Joint Subgroup-Multiplicity Estimate on `G_a × G_m^n` over `ℝ`**:
Let `P ∈ ℝ[X₀, X₁, ..., Xₙ]` be a nonzero polynomial with `deg_{X₀} P ≤ D₀` and `deg_{Xᵢ} P ≤ Dᵢ`,
and let `α ∈ (ℝ_{>0})^n` avoid proper algebraic subgroups of `G_m^n` up to `D`. Let
`w = (log α₁, ..., log αₙ)`. If `P` vanishes to order at least `T` along `D_{(1, w)}` at every
subgroup point `(s, α₁^s, ..., αₙ^s)` for `0 ≤ s < S`, then
`S · T < (D₀ + 1) · ∏ (Dᵢ + 1)`. -/
theorem subgroup_multiplicity_estimate_real {n : ℕ}
    (D₀ : ℕ) (D : Fin n → ℕ) (P : GroupPoly n ℝ) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hAvoid : AvoidsProperSubgroups D α)
    (S T : ℕ)
    (hvan : ∀ s < S,
      VanishesToOrder 1 (fun i => Real.log (α i)) (s : ℝ) (fun i => (α i) ^ s) T P) :
    S * T < (D₀ + 1) * ∏ i : Fin n, (D i + 1) := by
  let w : Fin n → ℝ := fun i => Real.log (α i)
  let Z : Finset ℝ := (Finset.range S).image (Nat.cast : ℕ → ℝ)
  have hZ_card : Z.card = S := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hZ : TotalZeroMult
      (expPoly (degreeBox D) (coeffPoly P) (fun e => ∑ i, w i * (e i : ℝ))) Z (fun _ => T) := by
    intro x hx k hk
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rw [Finset.mem_range] at hs
    rw [iterate_deriv_expPoly_eq_evalPoint hD w k (s : ℝ)]
    have hexp : (fun i => Real.exp ((s : ℝ) * w i)) = (fun i => (α i) ^ s) := by
      funext i
      simp only [w]
      rw [Real.exp_nat_mul, Real.exp_log (hα i)]
    rw [hexp]
    exact hvan s hs k hk
  have hinj : Set.InjOn (fun e : Fin n → ℕ => ∑ i, w i * (e i : ℝ)) (degreeBox D) := by
    have hT := tangentAvoidsHyperplanes_log_of_avoidsProperSubgroups hα hAvoid
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    have h1 : ∀ i, e₁ i ≤ D i := by
      intro i
      have hi := (Fintype.mem_piFinset.mp he₁) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 : ∀ i, e₂ i ≤ D i := by
      intro i
      have hi := (Fintype.mem_piFinset.mp he₂) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let m : Fin n → ℤ := fun i => (e₁ i : ℤ) - (e₂ i : ℤ)
    have hm_bound : ∀ i, |m i| ≤ (D i : ℤ) := by
      intro i
      have hi1 : (e₁ i : ℤ) ≤ D i := Int.ofNat_le.mpr (h1 i)
      have hi2 : (e₂ i : ℤ) ≤ D i := Int.ofNat_le.mpr (h2 i)
      dsimp only [m]
      rw [abs_le]
      omega
    have hm_sum : ∑ i, (m i : ℝ) * w i = 0 := by
      have : ∑ i, (m i : ℝ) * w i =
          (∑ i, w i * (e₁ i : ℝ)) - (∑ i, w i * (e₂ i : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [m, Int.cast_sub, Int.cast_natCast]
        ring
      rw [this, heq, sub_self]
    have hm0 : m = 0 := hT m hm_bound hm_sum
    funext i
    have hmi : m i = 0 := congr_fun hm0 i
    dsimp only [m] at hmi
    omega
  have hdeg : ∀ e ∈ degreeBox D, (coeffPoly P e).natDegree ≤ D₀ := fun e _ =>
    le_trans (natDegree_coeffPoly_le P e) hD₀
  have hne : ∃ e ∈ degreeBox D, coeffPoly P e ≠ 0 := by
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
    rcases hsupp with ⟨d, hd⟩
    refine ⟨fun i => d (some i), ?_, ?_⟩
    · rw [degreeBox, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact le_trans (MvPolynomial.le_degreeOf_of_mem_support (some i) hd) (hD i)
    · intro h0
      have hc : (coeffPoly P (fun i => d (some i))).coeff (d none) = 0 := by
        rw [h0, Polynomial.coeff_zero]
      rw [coeff_coeffPoly] at hc
      have hmk : mkExp (d none) (fun i => d (some i)) = d := by
        ext x
        cases x <;> simp [mkExp]
      rw [hmk] at hc
      exact (MvPolynomial.mem_support_iff.mp hd) hc
  have hlt := expPoly_totalZeroMult_lt (degreeBox D) (coeffPoly P)
    (fun e => ∑ i, w i * (e i : ℝ)) D₀ hinj hdeg hne Z (fun _ => T) hZ
  have hsum : ∑ _x ∈ Z, T = S * T := by
    rw [Finset.sum_const, smul_eq_mul, hZ_card]
  rw [hsum, card_degreeBox, Nat.mul_comm (∏ i, (D i + 1)) (D₀ + 1)] at hlt
  exact hlt

/-! ## Section 7: Liouville Lower Bounds at Nonvanishing Points (via `WeilHeightSiegel`) -/

/-- **Subgroup Zero Estimate with Liouville Lower Bound**:
Over a number field `K` with complex embedding `σ : K →+* ℂ`, any nonzero polynomial `P` on
`G_a × G_m^n` of multidegree `≤ (D₀, D)` has a nonvanishing subgroup point
`ξ = P(s · t₀, α^s)` with `s < (D₀ + 1) ∏ (Dᵢ + 1)` satisfying the explicit Liouville height
lower bound `exp(-[K:ℚ] · h(ξ)) ≤ ‖σ(ξ)‖`. -/
theorem subgroup_zero_estimate_liouville {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (D₀ : ℕ) (D : Fin n → ℕ) (P : GroupPoly n K) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (t₀ : K) (ht₀ : t₀ ≠ 0) (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (hAvoid : AvoidsProperSubgroups D α) :
    ∃ s < (D₀ + 1) * ∏ i : Fin n, (D i + 1),
      let ξ := evalPoint ((s : K) * t₀) (fun i => (α i) ^ s) P
      ξ ≠ 0 ∧
        Real.exp (-(Module.finrank ℚ K : ℝ) * WeilHeightSiegel.weilHeight ξ) ≤ ‖σ ξ‖ := by
  obtain ⟨s, hs, hne⟩ := subgroup_zero_estimate D₀ D P hP hD₀ hD t₀ ht₀ α hα hAvoid
  exact ⟨s, hs, hne, WeilHeightSiegel.liouville_inequality σ hne⟩

/-- **Single-Point Multiplicity Estimate with Liouville Lower Bound**:
Over a number field `K` with complex embedding `σ : K →+* ℂ`, any nonzero polynomial `P` on
`G_a × G_m^n` of multidegree `≤ (D₀, D)` has a nonvanishing directional derivative
`ξ = (D_w^k P)(p₀, α)` with `k < (D₀ + 1) ∏ (Dᵢ + 1)` satisfying the explicit Liouville height
lower bound `exp(-[K:ℚ] · h(ξ)) ≤ ‖σ(ξ)‖`. -/
theorem single_point_multiplicity_liouville {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (D₀ : ℕ) (D : Fin n → ℕ) (P : GroupPoly n K) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (w₀ : K) (hw₀ : w₀ ≠ 0) (w : Fin n → K) (hw : TangentAvoidsHyperplanes D w)
    (p₀ : K) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) :
    ∃ k < (D₀ + 1) * ∏ i : Fin n, (D i + 1),
      let ξ := evalPoint p₀ α ((tangentDeriv w₀ w)^[k] P)
      ξ ≠ 0 ∧
        Real.exp (-(Module.finrank ℚ K : ℝ) * WeilHeightSiegel.weilHeight ξ) ≤ ‖σ ξ‖ := by
  have hnot := single_point_multiplicity_estimate D₀ D P hP hD₀ hD w₀ hw₀ w hw p₀ α hα
  simp only [VanishesToOrder, not_forall] at hnot
  obtain ⟨k, hk, hne⟩ := hnot
  exact ⟨k, hk, hne, WeilHeightSiegel.liouville_inequality σ hne⟩

end PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate
