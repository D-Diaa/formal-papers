module

public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spectral Gap for the One-Dimensional and Rooted-Forest East Models

Finite-volume Bernoulli product variance, rooted-forest East Dirichlet form, the two-block
Cauchy–Schwarz spectral gap bound, overlapping block bisection (Cancrini–Martinelli–Roberto–
Toninelli), the strictly positive uniform spectral gap `ProbabilityTheory.eastInfiniteGap`, and
the spanning-forest comparison theorem (Chleboun–Faggionato–Martinelli).

## Main declarations

- `ProbabilityTheory.boolProdVar`, `ProbabilityTheory.boolSiteVar`,
  `ProbabilityTheory.boolProdVar_sum_eq`: product variance, single-site variance, and ANOVA.
- `ProbabilityTheory.eastTreeFac`, `ProbabilityTheory.eastTreeDirichlet`,
  `ProbabilityTheory.HasEastTreePoincare`, `ProbabilityTheory.east1DParent`,
  `ProbabilityTheory.east1DDirichlet`, `ProbabilityTheory.HasEast1DPoincare`.
- `ProbabilityTheory.twoBlock_boolProdVar_le`, `ProbabilityTheory.hasEast1DPoincare_pow`,
  `ProbabilityTheory.hasEast1DPoincare_bisect`.
- `ProbabilityTheory.eastInfiniteGap`, `ProbabilityTheory.eastInfiniteGap_pos`,
  `ProbabilityTheory.eastInfiniteGap_mul_boolProdVar_le`,
  `ProbabilityTheory.hasEast1DPoincare_inv_eastInfiniteGap`.
- `ProbabilityTheory.eastInfiniteGap_mul_boolProdVar_le_eastTreeDirichlet`,
  `ProbabilityTheory.hasEastTreePoincare_inv_eastInfiniteGap`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval

local notation "μB" => bernoulliHomMeasure

/-! ### Private Bernoulli product weight utilities -/

section WeightHelpers
variable {V W A B : Type*}
private def bernW [Fintype V] (p : unitInterval) (η : V → Bool) : ℝ :=
  ∏ i : V, if η i then (p : ℝ) else 1 - (p : ℝ)
private lemma bernW_nonneg [Fintype V] (p : unitInterval) (η : V → Bool) : 0 ≤ bernW p η :=
  Finset.prod_nonneg fun i _ ↦ by cases η i <;> [exact sub_nonneg.mpr p.2.2; exact p.2.1]
private lemma integral_eq_sum_bernW [Fintype V] [DecidableEq V] (p : unitInterval)
    (f : (V → Bool) → ℝ) : ∫ η, f η ∂μB V p = ∑ η : V → Bool, bernW p η * f η := by
  rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]; rfl
private lemma sum_bernW_eq_one [Fintype V] [DecidableEq V] (p : unitInterval) :
    ∑ η : V → Bool, bernW p η = 1 := by
  have h := integral_eq_sum_bernW (V := V) p (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h; exact h.symm
private lemma measureReal_eq_sum_bernW [Fintype V] [DecidableEq V] (p : unitInterval)
    (s : Set (V → Bool)) : (μB V p).real s = ∑ η : V → Bool, s.indicator (bernW p) η := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]; rfl
private lemma bernW_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (p : unitInterval)
    (η : W → Bool) : bernW p (η ∘ e) = bernW p η := Fintype.prod_equiv e _ _ fun _ ↦ rfl
private lemma bernW_sumElim [Fintype A] [Fintype B] (p : unitInterval) (a : A → Bool)
    (b : B → Bool) : bernW p (Sum.elim a b) = bernW p a * bernW p b := by
  unfold bernW; rw [Fintype.prod_sum_type]; rfl
private lemma sum_pi_equiv [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (F : (V → Bool) → ℝ) : ∑ η : V → Bool, F η = ∑ ζ : W → Bool, F (ζ ∘ e) :=
  Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun _ ↦ by congr 1; ext v; simp
private lemma sum_pi_sum_type [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (F : ((A ⊕ B) → Bool) → ℝ) :
    ∑ η : (A ⊕ B) → Bool, F η = ∑ a : A → Bool, ∑ b : B → Bool, F (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B Bool) _ _ fun _ ↦ by
    congr 1; ext x; cases x <;> rfl
private lemma int_congr {p : unitInterval} {f g : (V → Bool) → ℝ} (h : ∀ η, f η = g η) :
    ∫ η, f η ∂μB V p = ∫ η, g η ∂μB V p := integral_congr_ae (Filter.Eventually.of_forall h)
private lemma int_mono [Finite V] {p : unitInterval} {f g : (V → Bool) → ℝ} (h : ∀ η, f η ≤ g η) :
    ∫ η, f η ∂μB V p ≤ ∫ η, g η ∂μB V p := integral_mono Integrable.of_finite Integrable.of_finite h
private lemma int_zero {p : unitInterval} {f : (V → Bool) → ℝ} (h : ∀ η, f η = 0) :
    ∫ η, f η ∂μB V p = 0 := integral_eq_zero_of_ae (Filter.Eventually.of_forall h)
private lemma int_const (p : unitInterval) (c : ℝ) : ∫ _ : V → Bool, c ∂μB V p = c := by simp
private lemma int_add [Finite V] {p : unitInterval} {f g : (V → Bool) → ℝ} :
    ∫ η, (f η + g η) ∂μB V p = (∫ η, f η ∂μB V p) + ∫ η, g η ∂μB V p :=
  integral_add Integrable.of_finite Integrable.of_finite
private lemma int_sub [Finite V] {p : unitInterval} {f g : (V → Bool) → ℝ} :
    ∫ η, (f η - g η) ∂μB V p = (∫ η, f η ∂μB V p) - ∫ η, g η ∂μB V p :=
  integral_sub Integrable.of_finite Integrable.of_finite
private lemma integral_comp_equiv [Finite V] (e : V ≃ W) (p : unitInterval) (f : (V → Bool) → ℝ) :
    ∫ ζ, f (ζ ∘ e) ∂μB W p = ∫ η, f η ∂μB V p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofEquiv V e
  rw [integral_eq_sum_bernW, integral_eq_sum_bernW, sum_pi_equiv e]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [bernW_comp_equiv e]
private lemma integral_sum_type [Finite A] [Finite B] (p : unitInterval)
    (f : ((A ⊕ B) → Bool) → ℝ) :
    ∫ η, f η ∂μB (A ⊕ B) p = ∫ a, (∫ b, f (Sum.elim a b) ∂μB B p) ∂μB A p := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  simp_rw [integral_eq_sum_bernW]; rw [sum_pi_sum_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [bernW_sumElim, mul_assoc]
private lemma integral_split [Finite A] [Finite B] (e : A ⊕ B ≃ V) (p : unitInterval)
    (f : (V → Bool) → ℝ) :
    ∫ a, (∫ b, f (Sum.elim a b ∘ e.symm) ∂μB B p) ∂μB A p = ∫ η, f η ∂μB V p := by
  have : Finite V := Finite.of_equiv _ e
  rw [← integral_sum_type p (fun ab ↦ f (ab ∘ e.symm)), integral_comp_equiv e.symm]
private lemma bern_integral_sum {ι : Type*} [Fintype ι] [Finite V] (p : unitInterval)
    (g : ι → (V → Bool) → ℝ) : ∫ η, (∑ i : ι, g i η) ∂μB V p = ∑ i : ι, ∫ η, g i η ∂μB V p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  simp_rw [integral_eq_sum_bernW, Finset.mul_sum]; exact Finset.sum_comm
private lemma bern_integral_swap [Finite A] [Finite B] (p : unitInterval)
    (F : (A → Bool) → (B → Bool) → ℝ) :
    ∫ a, (∫ b, F a b ∂μB B p) ∂μB A p = ∫ b, (∫ a, F a b ∂μB A p) ∂μB B p := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  simp_rw [integral_eq_sum_bernW, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma int_mul_sq_le [Finite V] (p : unitInterval) (X Y : (V → Bool) → ℝ) :
    (∫ η, X η * Y η ∂μB V p) ^ 2 ≤ (∫ η, X η ^ 2 ∂μB V p) * (∫ η, Y η ^ 2 ∂μB V p) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; simp_rw [integral_eq_sum_bernW]
  have h1 : ∀ η, (Real.sqrt (bernW p η) * X η) * (Real.sqrt (bernW p η) * Y η) =
      bernW p η * (X η * Y η) := fun η ↦ by
    linear_combination X η * Y η * Real.mul_self_sqrt (bernW_nonneg p η)
  have h2 : ∀ η (Z : (V → Bool) → ℝ), (Real.sqrt (bernW p η) * Z η) ^ 2 = bernW p η * Z η ^ 2 :=
    fun η Z ↦ by rw [mul_pow, Real.sq_sqrt (bernW_nonneg p η)]
  simpa only [h1, h2] using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun η ↦ Real.sqrt (bernW p η) * X η) (g := fun η ↦ Real.sqrt (bernW p η) * Y η)
private lemma sq_integral_le_integral_sq [Finite V] (p : unitInterval) (g : (V → Bool) → ℝ) :
    (∫ η, g η ∂μB V p) ^ 2 ≤ ∫ η, g η ^ 2 ∂μB V p := by
  simpa [int_const] using int_mul_sq_le p (fun _ ↦ 1) g
private lemma setCoord_comp_equiv (e : V ≃ W) (ζ : W → Bool) (x : V) (b : Bool) :
    setCoord (ζ ∘ e) x b = (setCoord ζ (e x) b) ∘ e := by
  ext v; by_cases hv : v = x
  · subst hv; simp
  · simp [setCoord_of_ne _ _ hv, setCoord_of_ne _ _ (fun h ↦ hv (e.injective h))]
private lemma setCoord_join_inl (e : A ⊕ B ≃ V) (a : A → Bool) (b : B → Bool) (x : A) (c : Bool) :
    Sum.elim (setCoord a x c) b ∘ e.symm = setCoord (Sum.elim a b ∘ e.symm) (e (Sum.inl x)) c := by
  ext z; by_cases hz : z = e (Sum.inl x)
  · subst hz; simp
  · rw [setCoord_of_ne _ _ hz, Function.comp_apply, Function.comp_apply]; cases h : e.symm z with
    | inl y => simp [setCoord_of_ne _ _ (fun hyx : y = x ↦ hz (by subst hyx; rw [← h]; simp))]
    | inr _ => rfl
private lemma setCoord_join_inr (e : A ⊕ B ≃ V) (a : A → Bool) (b : B → Bool) (x : B) (c : Bool) :
    Sum.elim a (setCoord b x c) ∘ e.symm = setCoord (Sum.elim a b ∘ e.symm) (e (Sum.inr x)) c := by
  ext z; by_cases hz : z = e (Sum.inr x)
  · subst hz; simp
  · rw [setCoord_of_ne _ _ hz, Function.comp_apply, Function.comp_apply]; cases h : e.symm z with
    | inl _ => rfl
    | inr y => simp [setCoord_of_ne _ _ (fun hyx : y = x ↦ hz (by subst hyx; rw [← h]; simp))]
private def finSplitEquiv {N m : ℕ} (hm : m ≤ N) : Fin m ⊕ Fin (N - m) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]
end WeightHelpers

/-! ### Finite Bernoulli-product variance and single-site variance -/

section VarianceAndSiteVar
variable {V W A B : Type*}
/-- Bernoulli product variance
$\mathrm{Var}_p(f) = \int (f(\eta) - \mathbb{E}_p[f])^2 \, d\mathbb{P}_p$. -/
noncomputable def boolProdVar (p : unitInterval) (f : (V → Bool) → ℝ) : ℝ :=
  ∫ η, (f η - ∫ ξ, f ξ ∂bernoulliHomMeasure V p) ^ 2 ∂bernoulliHomMeasure V p
theorem boolProdVar_def (p : unitInterval) (f : (V → Bool) → ℝ) : boolProdVar p f =
    ∫ η, (f η - ∫ ξ, f ξ ∂bernoulliHomMeasure V p) ^ 2 ∂bernoulliHomMeasure V p := rfl
theorem boolProdVar_eq_tsum [Fintype V] (p : unitInterval) (f : (V → Bool) → ℝ) :
    boolProdVar p f = ∑' η : V → Bool, (∏ i : V, if η i then (p : ℝ) else 1 - (p : ℝ)) *
      (f η - ∑' ξ : V → Bool, (∏ i : V, if ξ i then (p : ℝ) else 1 - (p : ℝ)) * f ξ) ^ 2 := by
  rw [boolProdVar_def, bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype,
    integral_bernoulliProdMeasure_fintype]
theorem boolProdVar_nonneg (p : unitInterval) (f : (V → Bool) → ℝ) : 0 ≤ boolProdVar p f :=
  integral_nonneg fun _ ↦ sq_nonneg _
@[simp] theorem boolProdVar_const (p : unitInterval) (c : ℝ) :
    boolProdVar p (fun _ : V → Bool ↦ c) = 0 := by simp [boolProdVar_def]
@[simp] theorem boolProdVar_add_const [Finite V] (p : unitInterval) (f : (V → Bool) → ℝ) (c : ℝ) :
    boolProdVar p (fun η ↦ f η + c) = boolProdVar p f := by
  rw [boolProdVar_def, boolProdVar_def, int_add, int_const]; exact int_congr fun _ ↦ by ring
@[simp] theorem boolProdVar_sub_const [Finite V] (p : unitInterval) (f : (V → Bool) → ℝ) (c : ℝ) :
    boolProdVar p (fun η ↦ f η - c) = boolProdVar p f := by simp [sub_eq_add_neg]
/-- Computational formula $\mathrm{Var}_p(f) = \mathbb{E}_p[f^2] - \mathbb{E}_p[f]^2$. -/
theorem boolProdVar_eq_integral_sq_sub_sq [Finite V] (p : unitInterval) (f : (V → Bool) → ℝ) :
    boolProdVar p f =
      (∫ η, f η ^ 2 ∂bernoulliHomMeasure V p) - (∫ η, f η ∂bernoulliHomMeasure V p) ^ 2 := by
  set m := ∫ ξ, f ξ ∂μB V p
  rw [boolProdVar_def, int_congr (fun η ↦ show (f η - m) ^ 2 = f η ^ 2 - 2 * m * f η + m ^ 2 by
    ring), int_add, int_sub, integral_const_mul, int_const]; ring
@[simp, grind =] theorem boolProdVar_eq_zero_of_isEmpty [IsEmpty V] (p : unitInterval)
    (f : (V → Bool) → ℝ) : boolProdVar p f = 0 := by
  rw [show f = fun _ ↦ f isEmptyElim from funext fun η ↦ congrArg f (Subsingleton.elim η _),
    boolProdVar_const]
theorem boolProdVar_congr_equiv [Finite V] (e : V ≃ W) (p : unitInterval) (f : (V → Bool) → ℝ) :
    boolProdVar p (fun ζ : W → Bool ↦ f (ζ ∘ e)) = boolProdVar p f := by
  rw [boolProdVar_def, boolProdVar_def, integral_comp_equiv e]
  exact integral_comp_equiv e p (fun η ↦ (f η - ∫ ξ, f ξ ∂μB V p) ^ 2)
/-- Law of total variance (ANOVA decomposition) across disjoint coordinate blocks `A ⊕ B`. -/
theorem boolProdVar_sum_eq [Finite A] [Finite B] (p : unitInterval) (f : ((A ⊕ B) → Bool) → ℝ) :
    boolProdVar p f =
      boolProdVar p (fun a : A → Bool ↦ ∫ b, f (Sum.elim a b) ∂bernoulliHomMeasure B p) +
        ∫ a : A → Bool, boolProdVar p (fun b : B → Bool ↦ f (Sum.elim a b))
          ∂bernoulliHomMeasure A p := by
  rw [boolProdVar_eq_integral_sq_sub_sq, boolProdVar_eq_integral_sq_sub_sq]
  simp_rw [boolProdVar_eq_integral_sq_sub_sq, int_sub]
  rw [← integral_sum_type p f, integral_sum_type p (fun η ↦ f η ^ 2)]; ring
/-- Single-site Bernoulli variance at site $x \in V$. -/
noncomputable def boolSiteVar (p : unitInterval) (x : V) (f : (V → Bool) → ℝ) (η : V → Bool) : ℝ :=
  (p : ℝ) * (1 - (p : ℝ)) * (f (setCoord η x true) - f (setCoord η x false)) ^ 2
theorem boolSiteVar_def (p : unitInterval) (x : V) (f : (V → Bool) → ℝ) (η : V → Bool) :
    boolSiteVar p x f η =
      (p : ℝ) * (1 - (p : ℝ)) * (f (setCoord η x true) - f (setCoord η x false)) ^ 2 := rfl
theorem boolSiteVar_nonneg (p : unitInterval) (x : V) (f : (V → Bool) → ℝ) (η : V → Bool) :
    0 ≤ boolSiteVar p x f η := mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (sq_nonneg _)
@[simp, grind =] theorem boolSiteVar_setCoord_same (p : unitInterval) (x : V) (f : (V → Bool) → ℝ)
    (η : V → Bool) (b : Bool) : boolSiteVar p x f (setCoord η x b) = boolSiteVar p x f η := by
  simp [boolSiteVar_def]
@[simp] theorem boolSiteVar_const (p : unitInterval) (x : V) (c : ℝ) (η : V → Bool) :
    boolSiteVar p x (fun _ ↦ c) η = 0 := by simp [boolSiteVar_def]
@[simp] theorem boolSiteVar_add_const (p : unitInterval) (x : V) (f : (V → Bool) → ℝ) (c : ℝ)
    (η : V → Bool) : boolSiteVar p x (fun ξ ↦ f ξ + c) η = boolSiteVar p x f η := by
  simp [boolSiteVar_def]
private lemma boolProdVar_unique [Unique V] (p : unitInterval) (f : (V → Bool) → ℝ) :
    boolProdVar p f = (p : ℝ) * (1 - (p : ℝ)) * (f (fun _ ↦ true) - f (fun _ ↦ false)) ^ 2 := by
  classical
  rw [boolProdVar_eq_integral_sq_sub_sq]; simp_rw [integral_eq_sum_bernW]
  let e : Bool ≃ (V → Bool) := (Equiv.funUnique V Bool).symm
  have hsum : ∀ g : (V → Bool) → ℝ, ∑ η : V → Bool, bernW p η * g η =
      (p : ℝ) * g (fun _ ↦ true) + (1 - (p : ℝ)) * g (fun _ ↦ false) := fun g ↦ by
    rw [← Fintype.sum_equiv e (fun b ↦ bernW p (e b) * g (e b)) _ (fun _ ↦ rfl)]
    simp [bernW, e]; rfl
  rw [hsum (fun η ↦ f η ^ 2), hsum f]; ring
/-- On `Fin 1`, `boolProdVar p f = p(1 - p)(f(1) - f(0))^2`. -/
theorem boolProdVar_fin_one (p : unitInterval) (f : (Fin 1 → Bool) → ℝ) :
    boolProdVar p f = (p : ℝ) * (1 - (p : ℝ)) * (f (fun _ ↦ true) - f (fun _ ↦ false)) ^ 2 :=
  boolProdVar_unique p f
end VarianceAndSiteVar

/-! ### Rooted-forest East Dirichlet form and 1D specialization -/

section TreeDirichlet
variable {V W : Type*}
/-- East facilitation indicator at site `x` for a parent map `par : V → Option V`. -/
def eastTreeFac (par : V → Option V) (x : V) (η : V → Bool) : ℝ :=
  match par x with | none => 1 | some u => if η u = false then 1 else 0
theorem eastTreeFac_def (par : V → Option V) (x : V) (η : V → Bool) : eastTreeFac par x η =
    match par x with | none => 1 | some u => if η u = false then 1 else 0 := rfl
@[simp, grind =] theorem eastTreeFac_none {par : V → Option V} {x : V} (hx : par x = none)
    (η : V → Bool) : eastTreeFac par x η = 1 := by simp [eastTreeFac_def, hx]
@[simp] theorem eastTreeFac_some_false {par : V → Option V} {x u : V} (hx : par x = some u)
    {η : V → Bool} (hu : η u = false) : eastTreeFac par x η = 1 := by simp [eastTreeFac_def, hx, hu]
@[simp] theorem eastTreeFac_some_true {par : V → Option V} {x u : V} (hx : par x = some u)
    {η : V → Bool} (hu : η u = true) : eastTreeFac par x η = 0 := by simp [eastTreeFac_def, hx, hu]
theorem eastTreeFac_nonneg (par : V → Option V) (x : V) (η : V → Bool) :
    0 ≤ eastTreeFac par x η := by
  rw [eastTreeFac_def]; cases par x with | none => norm_num | some u => cases h : η u <;> simp [h]
theorem eastTreeFac_le_one (par : V → Option V) (x : V) (η : V → Bool) :
    eastTreeFac par x η ≤ 1 := by
  rw [eastTreeFac_def]; cases par x with | none => norm_num | some u => cases h : η u <;> simp [h]
/-- Rooted-forest East Dirichlet form associated with parent map `par : V → Option V`. -/
noncomputable def eastTreeDirichlet [Fintype V] (par : V → Option V) (p : unitInterval)
    (f : (V → Bool) → ℝ) : ℝ :=
  ∑ x : V, ∫ η, eastTreeFac par x η * boolSiteVar p x f η ∂bernoulliHomMeasure V p
theorem eastTreeDirichlet_def [Fintype V] (par : V → Option V) (p : unitInterval)
    (f : (V → Bool) → ℝ) : eastTreeDirichlet par p f =
      ∑ x : V, ∫ η, eastTreeFac par x η * boolSiteVar p x f η ∂bernoulliHomMeasure V p := rfl
theorem eastTreeDirichlet_nonneg [Fintype V] (par : V → Option V) (p : unitInterval)
    (f : (V → Bool) → ℝ) : 0 ≤ eastTreeDirichlet par p f := Finset.sum_nonneg fun x _ ↦
  integral_nonneg fun η ↦ mul_nonneg (eastTreeFac_nonneg par x η) (boolSiteVar_nonneg p x f η)
@[simp] theorem eastTreeDirichlet_const [Fintype V] (par : V → Option V) (p : unitInterval)
    (c : ℝ) : eastTreeDirichlet par p (fun _ ↦ c) = 0 := by simp [eastTreeDirichlet_def]
@[simp] theorem eastTreeDirichlet_add_const [Fintype V] (par : V → Option V) (p : unitInterval)
    (f : (V → Bool) → ℝ) (c : ℝ) :
    eastTreeDirichlet par p (fun η ↦ f η + c) = eastTreeDirichlet par p f := by
  simp [eastTreeDirichlet_def]
/-- Reindexing invariance of `eastTreeDirichlet` under a parent-preserving bijection `e : V ≃ W`. -/
theorem eastTreeDirichlet_congr_equiv [Fintype V] [Fintype W] (e : V ≃ W)
    (parV : V → Option V) (parW : W → Option W) (hpar : ∀ x : V, parW (e x) = (parV x).map e)
    (p : unitInterval) (f : (V → Bool) → ℝ) :
    eastTreeDirichlet parW p (fun ζ ↦ f (ζ ∘ e)) = eastTreeDirichlet parV p f := by
  rw [eastTreeDirichlet_def, eastTreeDirichlet_def]; symm
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  rw [← integral_comp_equiv e p (fun η ↦ eastTreeFac parV x η * boolSiteVar p x f η)]
  refine int_congr fun ζ ↦ ?_
  have hfac : eastTreeFac parV x (ζ ∘ e) = eastTreeFac parW (e x) ζ := by
    rw [eastTreeFac_def, eastTreeFac_def, hpar x]; cases parV x <;> simp
  simp only [hfac, boolSiteVar_def, setCoord_comp_equiv]
/-- Poincaré inequality predicate for the rooted-forest East model. -/
def HasEastTreePoincare [Fintype V] (par : V → Option V) (p : unitInterval) (C : ℝ) : Prop :=
  ∀ f : (V → Bool) → ℝ, boolProdVar p f ≤ C * eastTreeDirichlet par p f
theorem hasEastTreePoincare_def [Fintype V] (par : V → Option V) (p : unitInterval) (C : ℝ) :
    HasEastTreePoincare par p C =
      (∀ f : (V → Bool) → ℝ, boolProdVar p f ≤ C * eastTreeDirichlet par p f) := rfl
@[simp, grind =] theorem hasEastTreePoincare_iff [Fintype V] (par : V → Option V)
    (p : unitInterval) (C : ℝ) : HasEastTreePoincare par p C ↔
      ∀ f : (V → Bool) → ℝ, boolProdVar p f ≤ C * eastTreeDirichlet par p f := Iff.rfl
/-- One-dimensional East parent map on `Fin L` with fixed empty left boundary. -/
def east1DParent (L : ℕ) (i : Fin L) : Option (Fin L) :=
  match i with | ⟨0, _⟩ => none | ⟨k + 1, hk⟩ => some ⟨k, by omega⟩
theorem east1DParent_def (L : ℕ) (i : Fin L) : east1DParent L i =
    match i with | ⟨0, _⟩ => none | ⟨k + 1, hk⟩ => some ⟨k, by omega⟩ := rfl
@[simp, grind =] theorem east1DParent_zero (L : ℕ) : east1DParent (L + 1) 0 = none := rfl
@[simp, grind =] theorem east1DParent_succ (L : ℕ) (i : Fin L) :
    east1DParent (L + 1) i.succ = some i.castSucc := rfl
/-- One-dimensional East Dirichlet form on `Fin L` with fixed empty left boundary. -/
noncomputable def east1DDirichlet (p : unitInterval) (L : ℕ) (f : (Fin L → Bool) → ℝ) : ℝ :=
  eastTreeDirichlet (east1DParent L) p f
theorem east1DDirichlet_def (p : unitInterval) (L : ℕ) (f : (Fin L → Bool) → ℝ) :
    east1DDirichlet p L f = eastTreeDirichlet (east1DParent L) p f := rfl
theorem east1DDirichlet_nonneg (p : unitInterval) (L : ℕ) (f : (Fin L → Bool) → ℝ) :
    0 ≤ east1DDirichlet p L f := eastTreeDirichlet_nonneg (east1DParent L) p f
@[simp] theorem east1DDirichlet_const (p : unitInterval) (L : ℕ) (c : ℝ) :
    east1DDirichlet p L (fun _ ↦ c) = 0 := eastTreeDirichlet_const (east1DParent L) p c
@[simp, grind =] theorem east1DDirichlet_zero (p : unitInterval) (f : (Fin 0 → Bool) → ℝ) :
    east1DDirichlet p 0 f = 0 := by simp [east1DDirichlet_def, eastTreeDirichlet_def]
theorem east1DDirichlet_one (p : unitInterval) (f : (Fin 1 → Bool) → ℝ) :
    east1DDirichlet p 1 f = boolProdVar p f := by
  rw [east1DDirichlet_def, eastTreeDirichlet_def, Fin.sum_univ_one, boolProdVar_fin_one]
  refine (int_congr fun η ↦ ?_).trans (int_const p _)
  have hc : ∀ b : Bool, setCoord η (0 : Fin 1) b = fun _ ↦ b := fun b ↦
    funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
  simp [eastTreeFac_none (east1DParent_zero 0), boolSiteVar_def, hc]
/-- Poincaré inequality predicate for the 1D East model on `Fin L`. -/
def HasEast1DPoincare (p : unitInterval) (L : ℕ) (C : ℝ) : Prop :=
  HasEastTreePoincare (east1DParent L) p C
theorem hasEast1DPoincare_def (p : unitInterval) (L : ℕ) (C : ℝ) :
    HasEast1DPoincare p L C = HasEastTreePoincare (east1DParent L) p C := rfl
@[simp, grind =] theorem hasEast1DPoincare_iff (p : unitInterval) (L : ℕ) (C : ℝ) :
    HasEast1DPoincare p L C ↔
      ∀ f : (Fin L → Bool) → ℝ, boolProdVar p f ≤ C * east1DDirichlet p L f := Iff.rfl
private noncomputable def siteTerm (par : V → Option V) (p : unitInterval) (f : (V → Bool) → ℝ)
    (x : V) (η : V → Bool) : ℝ := eastTreeFac par x η * boolSiteVar p x f η
private lemma siteTerm_nonneg (par : V → Option V) (p : unitInterval) (f : (V → Bool) → ℝ)
    (x : V) (η : V → Bool) : 0 ≤ siteTerm par p f x η :=
  mul_nonneg (eastTreeFac_nonneg _ _ _) (boolSiteVar_nonneg _ _ _ _)
private lemma east1DDirichlet_prefix_eq {N m : ℕ} (hm : m ≤ N) (p : unitInterval)
    (f : (Fin N → Bool) → ℝ) :
    ∫ b : Fin (N - m) → Bool,
        east1DDirichlet p m (fun a ↦ f (Sum.elim a b ∘ (finSplitEquiv hm).symm)) ∂μB _ p =
      ∑ i : Fin m, ∫ η, siteTerm (east1DParent N) p f (finSplitEquiv hm (Sum.inl i)) η
        ∂μB (Fin N) p := by
  simp_rw [east1DDirichlet_def, eastTreeDirichlet_def]; rw [bern_integral_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bern_integral_swap, ← integral_split (finSplitEquiv hm) p]
  refine int_congr fun a ↦ int_congr fun b ↦ ?_
  have hfac : eastTreeFac (east1DParent m) i a =
      eastTreeFac (east1DParent N) (finSplitEquiv hm (Sum.inl i))
        (Sum.elim a b ∘ (finSplitEquiv hm).symm) := by
    rcases i with ⟨iv, hi⟩; cases iv with
    | zero => rfl
    | succ k =>
      have hp1 : east1DParent m ⟨k + 1, hi⟩ = some ⟨k, by omega⟩ := rfl
      have hp2 : east1DParent N (finSplitEquiv hm (Sum.inl ⟨k + 1, hi⟩)) =
          some (finSplitEquiv hm (Sum.inl ⟨k, by omega⟩)) := rfl
      simp only [eastTreeFac_def, hp1, hp2, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl]
  simp only [siteTerm, hfac, boolSiteVar_def, setCoord_join_inl (finSplitEquiv hm)]
/-- Monotonicity of the 1D East Poincaré inequality in system length `L₁ ≤ L₂`. -/
theorem hasEast1DPoincare_mono {p : unitInterval} {L₁ L₂ : ℕ} {C : ℝ} (hL : L₁ ≤ L₂)
    (hP : HasEast1DPoincare p L₂ C) : HasEast1DPoincare p L₁ C := by
  rw [hasEast1DPoincare_iff] at hP ⊢; intro f; let e := finSplitEquiv hL
  let fExt (ζ : Fin L₂ → Bool) : ℝ := f (fun i ↦ ζ (e (Sum.inl i)))
  have hvar : boolProdVar p fExt = boolProdVar p f := by
    rw [show fExt = fun ζ ↦ (fun ab ↦ f (ab ∘ Sum.inl)) (ζ ∘ e) from rfl,
      boolProdVar_congr_equiv e p (fun ab ↦ f (ab ∘ Sum.inl)), boolProdVar_sum_eq]
    have h1 : (fun a ↦ ∫ b : Fin (L₂ - L₁) → Bool, f (Sum.elim a b ∘ Sum.inl) ∂μB _ p) = f :=
      funext fun a ↦ int_const p (f a)
    have h2 : ∀ a, boolProdVar p (fun b : Fin (L₂ - L₁) → Bool ↦ f (Sum.elim a b ∘ Sum.inl)) = 0 :=
      fun a ↦ boolProdVar_const p (f a)
    simp_rw [h1, h2, integral_zero, add_zero]
  have hdir : east1DDirichlet p L₂ fExt = east1DDirichlet p L₁ f := by
    rw [east1DDirichlet_def, eastTreeDirichlet_def, ← Fintype.sum_equiv e
      (fun x ↦ ∫ η, siteTerm (east1DParent L₂) p fExt (e x) η ∂μB _ p) _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    have hz : ∑ j : Fin (L₂ - L₁),
        ∫ η, siteTerm (east1DParent L₂) p fExt (e (Sum.inr j)) η ∂μB _ p = 0 :=
      Finset.sum_eq_zero fun j _ ↦ int_zero fun η ↦ by
        have heq : fExt (setCoord η (e (Sum.inr j)) true) =
            fExt (setCoord η (e (Sum.inr j)) false) := by
          dsimp only [fExt]; congr 1; ext i
          have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h ↦ by cases e.injective h
          rw [setCoord_of_ne _ _ hne, setCoord_of_ne _ _ hne]
        simp [siteTerm, boolSiteVar_def, heq]
    rw [hz, add_zero, ← east1DDirichlet_prefix_eq hL p fExt]
    refine (int_congr fun b ↦ ?_).trans (int_const p _)
    congr 1; ext a; dsimp only [fExt]; congr 1; ext i; simp [e]
  have h := hP fExt; rwa [hvar, hdir] at h
theorem hasEast1DPoincare_zero (p : unitInterval) (C : ℝ) : HasEast1DPoincare p 0 C := by
  rw [hasEast1DPoincare_iff]; intro f; simp
theorem hasEast1DPoincare_one (p : unitInterval) : HasEast1DPoincare p 1 1 := by
  rw [hasEast1DPoincare_iff]; intro f; rw [east1DDirichlet_one, one_mul]
end TreeDirichlet

/-! ### Two-block spectral gap lemma -/

/-- **Two-block spectral gap inequality**: for finite blocks `A`, `B` and an event
$G \subseteq (A \to \mathrm{Bool})$ with $\varepsilon = \mathbb{P}_p(G^c) < 1$,
$$\mathrm{Var}_p(f) \le (1 - \sqrt{\varepsilon})^{-1}
  \bigl(\mathbb{E}_{B}[\mathrm{Var}_A(f)] + \mathbb{E}_A[\mathbf{1}_G \mathrm{Var}_B(f)]\bigr).$$ -/
theorem twoBlock_boolProdVar_le {A B : Type*} [Finite A] [Finite B]
    (p : unitInterval) (G : Set (A → Bool)) (hε : (bernoulliHomMeasure A p).real Gᶜ < 1)
    (f : ((A ⊕ B) → Bool) → ℝ) :
    boolProdVar p f ≤ (1 - Real.sqrt ((bernoulliHomMeasure A p).real Gᶜ))⁻¹ *
      ((∫ b : B → Bool, boolProdVar p (fun a : A → Bool ↦ f (Sum.elim a b))
          ∂bernoulliHomMeasure B p) +
       ∫ a : A → Bool,
         G.indicator (fun a' : A → Bool ↦ boolProdVar p (fun b : B → Bool ↦ f (Sum.elim a' b))) a
         ∂bernoulliHomMeasure A p) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  set ε := (μB A p).real Gᶜ; have hε_nn : 0 ≤ ε := measureReal_nonneg
  have hpos : 0 < 1 - Real.sqrt ε :=
    sub_pos.mpr <| (Real.sqrt_lt_sqrt hε_nn hε).trans_eq Real.sqrt_one
  rw [← mul_le_mul_iff_right₀ hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  let m : ℝ := ∫ ξ, f ξ ∂μB (A ⊕ B) p; let F (η : (A ⊕ B) → Bool) : ℝ := f η - m
  let v (b : B → Bool) : ℝ := ∫ a, F (Sum.elim a b) ∂μB A p
  let u (a : A → Bool) : ℝ := ∫ b, F (Sum.elim a b) ∂μB B p
  let V (η : (A ⊕ B) → Bool) : ℝ := v (η ∘ Sum.inr)
  let W (η : (A ⊕ B) → Bool) : ℝ := if (η ∘ Sum.inl) ∈ G then u (η ∘ Sum.inl) else F η
  let Vc (η : (A ⊕ B) → Bool) : ℝ := if (η ∘ Sum.inl) ∉ G then V η else 0
  set Nf := ∫ η, F η ^ 2 ∂μB (A ⊕ B) p; set Nv := ∫ η, V η ^ 2 ∂μB (A ⊕ B) p
  set Nw := ∫ η, W η ^ 2 ∂μB (A ⊕ B) p; set ip := ∫ η, V η * W η ∂μB (A ⊕ B) p
  have hnn : ∀ g : (A ⊕ B → Bool) → ℝ, 0 ≤ ∫ η, g η ^ 2 ∂μB (A ⊕ B) p :=
    fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsi : ∀ (a : A → Bool) (b : B → Bool), (Sum.elim a b ∘ Sum.inl) = a := fun _ _ ↦ rfl
  have hNv_eq : Nv = ∫ b, v b ^ 2 ∂μB B p := by
    rw [show Nv = ∫ a, (∫ b, v b ^ 2 ∂μB B p) ∂μB A p from integral_sum_type p _, int_const]
  have hv_mean : ∫ b, v b ∂μB B p = 0 := by
    rw [← bern_integral_swap, ← integral_sum_type p F, int_sub, int_const, sub_self]
  have hVA : ∫ b, boolProdVar p (fun a ↦ f (Sum.elim a b)) ∂μB B p = Nf - Nv := by
    rw [int_congr fun b ↦ by rw [← boolProdVar_sub_const p _ m, boolProdVar_eq_integral_sq_sub_sq],
      int_sub, bern_integral_swap, ← integral_sum_type p (fun η ↦ F η ^ 2), hNv_eq]
  have hVB : ∫ a, G.indicator (fun a' ↦ boolProdVar p (fun b ↦ f (Sum.elim a' b))) a ∂μB A p =
      Nf - Nw := by
    rw [show Nf = ∫ a, (∫ b, F (Sum.elim a b) ^ 2 ∂μB B p) ∂μB A p from integral_sum_type p _,
      show Nw = ∫ a, (∫ b, W (Sum.elim a b) ^ 2 ∂μB B p) ∂μB A p from integral_sum_type p _,
      ← int_sub]
    refine int_congr fun a ↦ ?_; by_cases ha : a ∈ G
    · rw [Set.indicator_of_mem ha, ← boolProdVar_sub_const p _ m, boolProdVar_eq_integral_sq_sub_sq,
        int_congr fun b ↦ show W (Sum.elim a b) ^ 2 = u a ^ 2 by simp [W, hsi, ha], int_const]
    · rw [Set.indicator_of_notMem ha,
        int_congr fun b ↦ show W (Sum.elim a b) ^ 2 = F (Sum.elim a b) ^ 2 by simp [W, hsi, ha],
        sub_self]
  have hFv : ∫ η, F η * V η ∂μB (A ⊕ B) p = Nv := by
    rw [integral_sum_type, bern_integral_swap, hNv_eq]
    exact int_congr fun b ↦ by
      change ∫ a, F (Sum.elim a b) * v b ∂μB A p = v b ^ 2; rw [integral_mul_const]; ring
  have hFw : ∫ η, F η * W η ∂μB (A ⊕ B) p = Nw := by
    rw [integral_sum_type,
      show Nw = ∫ a, (∫ b, W (Sum.elim a b) ^ 2 ∂μB B p) ∂μB A p from integral_sum_type p _]
    refine int_congr fun a ↦ ?_; by_cases ha : a ∈ G
    · rw [int_congr fun b ↦ show F (Sum.elim a b) * W (Sum.elim a b) = F (Sum.elim a b) * u a by
          simp [W, hsi, ha], integral_mul_const,
        int_congr fun b ↦ show W (Sum.elim a b) ^ 2 = u a ^ 2 by simp [W, hsi, ha], int_const]; ring
    · exact int_congr fun b ↦ by simp [W, hsi, ha, sq]
  have hipvw : ip = ∫ η, Vc η * W η ∂μB (A ⊕ B) p := by
    dsimp only [ip]; rw [integral_sum_type, integral_sum_type]; refine int_congr fun a ↦ ?_
    by_cases ha : a ∈ G
    · rw [int_congr fun b ↦ show V (Sum.elim a b) * W (Sum.elim a b) = v b * u a by
          simp [V, W, hsi, ha], integral_mul_const, hv_mean, zero_mul,
        int_zero fun b ↦ by simp [Vc, hsi, ha]]
    · exact int_congr fun b ↦ by simp [Vc, hsi, ha]
  have hVc_norm : ∫ η, Vc η ^ 2 ∂μB (A ⊕ B) p = ε * Nv := by
    rw [integral_sum_type, hNv_eq, int_congr fun a ↦ show ∫ b, Vc (Sum.elim a b) ^ 2 ∂μB B p =
        (if a ∉ G then (1 : ℝ) else 0) * ∫ b, v b ^ 2 ∂μB B p by
      by_cases ha : a ∈ G
      · simp only [ha, not_true_eq_false, ↓reduceIte, zero_mul]
        exact int_zero fun b ↦ by simp [Vc, hsi, ha]
      · simp only [ha, not_false_eq_true, ↓reduceIte, one_mul]
        exact int_congr fun b ↦ by simp [Vc, V, hsi, ha], integral_mul_const]
    rw [show ∫ a : A → Bool, (if a ∉ G then (1 : ℝ) else 0) ∂μB A p = ε by
      rw [show ε = (μB A p).real Gᶜ from rfl, integral_eq_sum_bernW, measureReal_eq_sum_bernW]
      exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ G <;> simp [ha]]
  have h2vw : 2 * ip ≤ Real.sqrt ε * (Nv + Nw) := by
    have hvw_sq : ip ^ 2 ≤ ε * Nv * Nw := by
      have h := int_mul_sq_le p Vc W; rwa [← hipvw, hVc_norm] at h
    have h1 : ip ≤ Real.sqrt (ε * Nv * Nw) :=
      (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hvw_sq)
    rw [mul_assoc, Real.sqrt_mul hε_nn, Real.sqrt_mul (hnn V)] at h1
    have := sq_nonneg (Real.sqrt Nv - Real.sqrt Nw)
    rw [sub_sq, Real.sq_sqrt (hnn V), Real.sq_sqrt (hnn W)] at this; nlinarith [Real.sqrt_nonneg ε]
  have hcs2 := int_mul_sq_le p F (fun η ↦ V η + W η)
  rw [int_congr fun η ↦ mul_add (F η) (V η) (W η), int_add, hFv, hFw,
    int_congr fun η ↦ show (V η + W η) ^ 2 = V η ^ 2 + W η ^ 2 + 2 * (V η * W η) by ring,
    int_add, int_add, integral_const_mul] at hcs2
  have hsum_le : Nv + Nw ≤ (1 + Real.sqrt ε) * Nf := by
    have hprod := hcs2.trans (mul_le_mul_of_nonneg_left (by linarith :
      Nv + Nw + 2 * ip ≤ (1 + Real.sqrt ε) * (Nv + Nw)) (hnn F))
    by_cases h0 : Nv + Nw = 0
    · rw [h0]; exact mul_nonneg (by linarith [Real.sqrt_nonneg ε]) (hnn F)
    · nlinarith [lt_of_le_of_ne (add_nonneg (hnn V) (hnn W)) (Ne.symm h0)]
  rw [show boolProdVar p f = Nf from rfl, hVA, hVB]; linarith

/-! ### Finite-volume 1D exponential bound -/

/-- Finite-volume 1D East Poincaré inequality: for every density $p < 1$ and every length
$L \in \mathbb{N}$, `HasEast1DPoincare p L ((1 - √p)⁻¹ ^ L)`. -/
theorem hasEast1DPoincare_pow (p : unitInterval) (hp1 : (p : ℝ) < 1) (L : ℕ) :
    HasEast1DPoincare p L ((1 - Real.sqrt (p : ℝ))⁻¹ ^ L) := by
  have hpos : 0 < 1 - Real.sqrt (p : ℝ) :=
    sub_pos.mpr <| (Real.sqrt_lt_sqrt p.2.1 hp1).trans_eq Real.sqrt_one
  have hinv_ge : 1 ≤ (1 - Real.sqrt (p : ℝ))⁻¹ :=
    (one_le_inv₀ hpos).mpr (by linarith [Real.sqrt_nonneg (p : ℝ)])
  induction L with
  | zero => exact hasEast1DPoincare_zero p _
  | succ n ih =>
    cases n with
    | zero =>
      rw [hasEast1DPoincare_iff]; intro f; rw [pow_one]
      exact (hasEast1DPoincare_one p f).trans
        (mul_le_mul_of_nonneg_right hinv_ge (east1DDirichlet_nonneg p 1 f))
    | succ k =>
      set m := k + 1; rw [hasEast1DPoincare_iff]; intro f
      have hm : m ≤ m + 1 := Nat.le_succ m; let e := finSplitEquiv hm
      let f' (ζ : Fin m ⊕ Fin (m + 1 - m) → Bool) : ℝ := f (ζ ∘ e.symm)
      let G : Set (Fin m → Bool) := {a | a ⟨k, Nat.lt_succ_self k⟩ = false}
      have hGc : (μB (Fin m) p).real Gᶜ = (p : ℝ) := by
        rw [show Gᶜ = {a : Fin m → Bool | a ⟨k, Nat.lt_succ_self k⟩ = true} by ext a; simp [G],
          bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
      have htwo := twoBlock_boolProdVar_le p G (by rw [hGc]; exact hp1) f'
      rw [hGc, show boolProdVar p f' = boolProdVar p f from
        by simpa [f'] using boolProdVar_congr_equiv e.symm p f] at htwo
      set C := (1 - Real.sqrt (p : ℝ))⁻¹ ^ m; let φ := siteTerm (east1DParent (m + 1)) p f
      have hterm1 : ∫ b, boolProdVar p (fun a ↦ f' (Sum.elim a b)) ∂μB _ p ≤
          C * ∑ i : Fin m, ∫ η, φ (e (Sum.inl i)) η ∂μB _ p :=
        (int_mono fun _ ↦ (hasEast1DPoincare_iff _ _ _).mp ih _).trans_eq <| by
          rw [integral_const_mul, east1DDirichlet_prefix_eq hm]
      let _ : Unique (Fin (m + 1 - m)) :=
        { default := ⟨0, by omega⟩, uniq := fun x ↦ by ext; dsimp; omega }
      have hterm2 : ∫ a, G.indicator (fun a' ↦ boolProdVar p (fun b ↦ f' (Sum.elim a' b))) a
          ∂μB (Fin m) p = ∫ η, φ (e (Sum.inr default)) η ∂μB (Fin (m + 1)) p := by
        rw [← integral_split e p (fun η ↦ φ (e (Sum.inr default)) η)]
        refine int_congr fun a ↦ (int_congr fun b ↦ ?_).trans (int_const p _) |>.symm
        have hbv : boolProdVar p (fun b' ↦ f' (Sum.elim a b')) =
            boolSiteVar p (e (Sum.inr default)) f (Sum.elim a b ∘ e.symm) := by
          rw [boolProdVar_unique]
          have hc : ∀ c : Bool, Sum.elim a (fun _ : Fin (m + 1 - m) ↦ c) ∘ e.symm =
              setCoord (Sum.elim a b ∘ e.symm) (e (Sum.inr default)) c := fun c ↦ by
            rw [← setCoord_join_inr e]; congr 2; ext x; rw [Subsingleton.elim x default]; simp
          simp only [boolSiteVar_def, f', hc true, hc false]
        have hpar : east1DParent (m + 1) (e (Sum.inr default)) = some ⟨k, by omega⟩ := by
          rw [show e (Sum.inr default) = Fin.last m by ext; change m + 0 = m; omega]; rfl
        have hev : (Sum.elim a b ∘ e.symm) ⟨k, by omega⟩ = a ⟨k, Nat.lt_succ_self k⟩ := by
          rw [show (⟨k, by omega⟩ : Fin (m + 1)) = e (Sum.inl ⟨k, Nat.lt_succ_self k⟩) from rfl]
          simp
        dsimp only [φ, siteTerm]; by_cases ha : a ∈ G
        · rw [Set.indicator_of_mem ha, hbv, eastTreeFac_some_false hpar (hev.trans ha), one_mul]
        · have htr : a ⟨k, Nat.lt_succ_self k⟩ = true := by
            cases hv : a ⟨k, Nat.lt_succ_self k⟩ <;> [exact absurd hv ha; rfl]
          rw [Set.indicator_of_notMem ha, eastTreeFac_some_true hpar (hev.trans htr), zero_mul]
      have hdir_split : east1DDirichlet p (m + 1) f =
          (∑ i : Fin m, ∫ η, φ (e (Sum.inl i)) η ∂μB _ p) +
          ∫ η, φ (e (Sum.inr default)) η ∂μB _ p := by
        rw [east1DDirichlet_def, eastTreeDirichlet_def, ← Fintype.sum_equiv e
          (fun x ↦ ∫ η, φ (e x) η ∂μB _ p) _ (fun _ ↦ rfl), Fintype.sum_sum_type]
        congr 1; exact Fintype.sum_unique _
      have ht2_le : ∫ η, φ (e (Sum.inr default)) η ∂μB _ p ≤
          C * ∫ η, φ (e (Sum.inr default)) η ∂μB _ p :=
        le_mul_of_one_le_left (integral_nonneg fun η ↦ siteTerm_nonneg _ _ _ _ η)
          (one_le_pow₀ (n := m) hinv_ge)
      rw [pow_succ', mul_assoc]
      refine htwo.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le))
      rw [hdir_split, mul_add, hterm2]; exact add_le_add hterm1 ht2_le

/-! ### Overlapping block bisection step -/

private lemma east1DDirichlet_suffix_of_false {N j : ℕ} (hj : j + 1 ≤ N)
    (p : unitInterval) (f : (Fin N → Bool) → ℝ) (x : Fin (j + 1) → Bool)
    (hx : x ⟨j, Nat.lt_succ_self j⟩ = false) :
    east1DDirichlet p (N - (j + 1)) (fun t ↦ f (Sum.elim x t ∘ (finSplitEquiv hj).symm)) =
      ∑ k : Fin (N - (j + 1)), ∫ t,
        siteTerm (east1DParent N) p f (finSplitEquiv hj (Sum.inr k))
          (Sum.elim x t ∘ (finSplitEquiv hj).symm) ∂μB _ p := by
  rw [east1DDirichlet_def, eastTreeDirichlet_def]
  refine Finset.sum_congr rfl fun k _ ↦ int_congr fun t ↦ ?_
  have hfac : eastTreeFac (east1DParent (N - (j + 1))) k t =
      eastTreeFac (east1DParent N) (finSplitEquiv hj (Sum.inr k))
        (Sum.elim x t ∘ (finSplitEquiv hj).symm) := by
    rcases k with ⟨kv, hk⟩; cases kv with
    | zero =>
      have hp2 : east1DParent N (finSplitEquiv hj (Sum.inr ⟨0, hk⟩)) = some ⟨j, by omega⟩ := by
        rw [show finSplitEquiv hj (Sum.inr ⟨0, hk⟩) = ⟨j + 1, by omega⟩ from
          Fin.ext (by change j + 1 + 0 = j + 1; omega)]; rfl
      have hxe : (Sum.elim x t ∘ (finSplitEquiv hj).symm) ⟨j, by omega⟩ = false := by
        rw [show (⟨j, by omega⟩ : Fin N) = finSplitEquiv hj (Sum.inl ⟨j, Nat.lt_succ_self j⟩)
          from rfl]; simpa using hx
      rw [eastTreeFac_none (rfl : east1DParent _ ⟨0, hk⟩ = none), eastTreeFac_some_false hp2 hxe]
    | succ k' =>
      have hp1 : east1DParent (N - (j + 1)) ⟨k' + 1, hk⟩ = some ⟨k', by omega⟩ := rfl
      have hp2 : east1DParent N (finSplitEquiv hj (Sum.inr ⟨k' + 1, hk⟩)) =
          some (finSplitEquiv hj (Sum.inr ⟨k', by omega⟩)) := by
        rw [show finSplitEquiv hj (Sum.inr ⟨k' + 1, hk⟩) = ⟨(j + 1 + k') + 1, by omega⟩ from
            Fin.ext (by change j + 1 + (k' + 1) = j + 1 + k' + 1; omega),
          show finSplitEquiv hj (Sum.inr ⟨k', by omega⟩) = ⟨j + 1 + k', by omega⟩ from rfl]; rfl
      simp only [eastTreeFac_def, hp1, hp2, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inr]
  simp only [siteTerm, hfac, boolSiteVar_def, setCoord_join_inr (finSplitEquiv hj)]
private lemma measureReal_all_true_suffix {a ℓ : ℕ} (p : unitInterval) :
    (μB (Fin (a + ℓ)) p).real {η | ∀ k : Fin ℓ, η ⟨a + k.val, by omega⟩ = true} = (p : ℝ) ^ ℓ := by
  classical
  let e : Fin a ⊕ Fin ℓ ≃ Fin (a + ℓ) := finSumFinEquiv
  rw [measureReal_eq_sum_bernW, sum_pi_equiv e.symm, sum_pi_sum_type]
  have hsum : ∀ x y,
      {η : Fin (a + ℓ) → Bool | ∀ k : Fin ℓ, η ⟨a + k.val, by omega⟩ = true}.indicator
        (bernW p) (Sum.elim x y ∘ e.symm) =
      if (∀ k : Fin ℓ, y k = true) then bernW p x * bernW p y else 0 := fun x y ↦ by
    have hmem : (∀ k : Fin ℓ, (Sum.elim x y ∘ e.symm) ⟨a + k.val, by omega⟩ = true) ↔
        ∀ k : Fin ℓ, y k = true := forall_congr' fun k ↦ by
      rw [show (⟨a + k.val, by omega⟩ : Fin (a + ℓ)) = e (Sum.inr k) from rfl]; simp
    by_cases hy : ∀ k : Fin ℓ, y k = true
    · rw [Set.indicator_of_mem (hmem.mpr hy), bernW_comp_equiv e.symm, bernW_sumElim]; simp [hy]
    · rw [Set.indicator_of_notMem (fun h ↦ hy (hmem.mp h))]; simp [hy]
  simp_rw [hsum]
  have hy_sum : ∀ x : Fin a → Bool,
      (∑ y : Fin ℓ → Bool, if (∀ k : Fin ℓ, y k = true) then bernW p x * bernW p y else 0) =
        bernW p x * (p : ℝ) ^ ℓ := fun x ↦ by
    rw [Finset.sum_eq_single (fun _ : Fin ℓ ↦ true)]
    · simp [bernW]
    · intro y _ hne; simp [show ¬ ∀ k : Fin ℓ, y k = true from fun h ↦ hne (funext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp_rw [hy_sum, ← Finset.sum_mul, sum_bernW_eq_one, one_mul]
private lemma leftmost_zero_partition {a ℓ : ℕ} (c : Fin (a + ℓ) → Bool)
    (g : (Fin (a + ℓ) → Bool) → ℝ) :
    {η : Fin (a + ℓ) → Bool | ∃ k : Fin ℓ, η ⟨a + k.val, by omega⟩ = false}.indicator g c =
      ∑ k : Fin ℓ, {η : Fin (a + ℓ) → Bool |
        (∀ m : Fin ℓ, m.val < k.val → η ⟨a + m.val, by omega⟩ = true) ∧
        η ⟨a + k.val, by omega⟩ = false}.indicator g c := by
  classical
  by_cases ha : ∃ k : Fin ℓ, c ⟨a + k.val, by omega⟩ = false
  · rw [Set.indicator_of_mem ha]
    have hex : ∃ m : ℕ, ∃ hm : m < ℓ, c ⟨a + m, by omega⟩ = false :=
      let ⟨k, hk⟩ := ha; ⟨k.val, k.isLt, hk⟩
    let k₀ : Fin ℓ := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
    have hk₀ : (∀ m : Fin ℓ, m.val < k₀.val → c ⟨a + m.val, by omega⟩ = true) ∧
        c ⟨a + k₀.val, by omega⟩ = false := ⟨fun m hm ↦ by
      cases hv : c ⟨a + m.val, by omega⟩
      · exact absurd ⟨m.isLt, hv⟩ (Nat.find_min hex hm)
      · rfl, (Nat.find_spec hex).2⟩
    rw [Finset.sum_eq_single k₀]
    · exact (Set.indicator_of_mem hk₀ g).symm
    · intro k _ hne; exact Set.indicator_of_notMem (fun (hmem : _ ∧ _) ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact absurd (hk₀.1 k hlt) (by rw [hmem.2]; decide)
        · exact absurd (hmem.1 k₀ hgt) (by rw [hk₀.2]; decide)) g
    · exact fun h ↦ absurd (Finset.mem_univ k₀) h
  · rw [Set.indicator_of_notMem ha]; symm
    exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun (hk : _ ∧ _) ↦ ha ⟨k, hk.2⟩) g
private lemma finSplit_reassoc {N b c : ℕ} (hcb : c ≤ b) (hbN : b ≤ N)
    (x : Fin c → Bool) (y : Fin (b - c) → Bool) (z : Fin (N - b) → Bool) :
    let eMB : Fin (b - c) ⊕ Fin (N - b) ≃ Fin (N - c) := finSumFinEquiv.trans (finCongr (by omega))
    Sum.elim (Sum.elim x y ∘ (finSplitEquiv hcb).symm) z ∘ (finSplitEquiv hbN).symm =
      Sum.elim x (Sum.elim y z ∘ eMB.symm) ∘ (finSplitEquiv (hcb.trans hbN)).symm := by
  intro eMB; set f1 := finSplitEquiv hcb; set f2 := finSplitEquiv hbN
  set f3 := finSplitEquiv (hcb.trans hbN); ext i; by_cases h1 : i.val < c
  · have hi1 : i = f2 (Sum.inl (f1 (Sum.inl ⟨i.val, h1⟩))) := rfl
    have hi2 : i = f3 (Sum.inl ⟨i.val, h1⟩) := rfl
    calc _ = x ⟨i.val, h1⟩ := by conv_lhs => rw [hi1]; simp
      _ = _ := by conv_rhs => rw [hi2]; simp
  · by_cases h2 : i.val < b
    · have hi1 : i = f2 (Sum.inl (f1 (Sum.inr ⟨i.val - c, by omega⟩))) :=
        Fin.ext (by change i.val = c + (i.val - c); omega)
      have hi2 : i = f3 (Sum.inr (eMB (Sum.inl ⟨i.val - c, by omega⟩))) :=
        Fin.ext (by change i.val = c + (i.val - c); omega)
      calc _ = y ⟨i.val - c, by omega⟩ := by conv_lhs => rw [hi1]; simp
        _ = _ := by conv_rhs => rw [hi2]; simp
    · have hi1 : i = f2 (Sum.inr ⟨i.val - b, by omega⟩) :=
        Fin.ext (by change i.val = b + (i.val - b); omega)
      have hi2 : i = f3 (Sum.inr (eMB (Sum.inr ⟨i.val - b, by omega⟩))) :=
        Fin.ext (by change i.val = c + ((b - c) + (i.val - b)); omega)
      calc _ = z ⟨i.val - b, by omega⟩ := by conv_lhs => rw [hi1]; simp
        _ = _ := by conv_rhs => rw [hi2]; simp
private lemma block_tail_k_bound {r a ℓ : ℕ} (ha_ge : r ≤ a) (hb4 : a + ℓ ≤ 4 * r)
    (p : unitInterval) {C : ℝ} (hC : 0 ≤ C) (hP : HasEast1DPoincare p (3 * r) C)
    (f : (Fin (4 * r) → Bool) → ℝ) (k : Fin ℓ) :
    let E : Set (Fin (a + ℓ) → Bool) :=
      {x | (∀ m : Fin ℓ, m.val < k.val → x ⟨a + m.val, by omega⟩ = true) ∧
           x ⟨a + k.val, by omega⟩ = false}
    let EG : Set (Fin (4 * r) → Bool) := {η | (fun i : Fin (a + ℓ) ↦ η ⟨i.val, by omega⟩) ∈ E}
    ∫ x, E.indicator (fun x' ↦ boolProdVar p (fun z ↦ f (Sum.elim x' z ∘ (finSplitEquiv hb4).symm)))
        x ∂μB (Fin (a + ℓ)) p ≤
      C * ∑ i : Fin (4 * r), if a + 1 ≤ i.val then
        ∫ η, EG.indicator (siteTerm (east1DParent (4 * r)) p f i) η ∂μB _ p else 0 := by
  intro E EG; set j := a + k.val
  have hj_b : j + 1 ≤ a + ℓ := by omega
  have hj_4 : j + 1 ≤ 4 * r := by omega
  let ePM := finSplitEquiv hj_b; let ePT := finSplitEquiv hj_4
  let eMB : Fin (a + ℓ - (j + 1)) ⊕ Fin (4 * r - (a + ℓ)) ≃ Fin (4 * r - (j + 1)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let E' : Set (Fin (j + 1) → Bool) :=
    {x | (∀ m : Fin ℓ, (hm : m.val < k.val) → x ⟨a + m.val, by omega⟩ = true) ∧
         x ⟨j, Nat.lt_succ_self j⟩ = false}
  have hpre : ∀ {M : ℕ} (h : j + 1 ≤ M) (x : Fin (j + 1) → Bool) (t : Fin (M - (j + 1)) → Bool)
      (q : ℕ) (hq : q < j + 1) (hqM : q < M),
      (Sum.elim x t ∘ (finSplitEquiv h).symm) ⟨q, hqM⟩ = x ⟨q, hq⟩ := fun h x t q hq hqM ↦ by
    rw [show (⟨q, hqM⟩ : Fin _) = finSplitEquiv h (Sum.inl ⟨q, hq⟩) from rfl]; simp
  have hE_iff : ∀ x y, (Sum.elim x y ∘ ePM.symm) ∈ E ↔ x ∈ E' := fun x y ↦
    and_congr (forall_congr' fun m ↦ forall_congr' fun hm ↦ by
      rw [hpre hj_b x y (a + m.val) (by omega) (by omega)])
      (by rw [hpre hj_b x y j (Nat.lt_succ_self j) (by omega)])
  have hEG_iff : ∀ x t, (Sum.elim x t ∘ ePT.symm) ∈ EG ↔ x ∈ E' := fun x t ↦
    and_congr (forall_congr' fun m ↦ forall_congr' fun hm ↦ by
      dsimp only; rw [hpre hj_4 x t (a + m.val) (by omega) (by omega)])
      (by dsimp only; rw [hpre hj_4 x t j (Nat.lt_succ_self j) (by omega)])
  let F (x' : Fin (j + 1) → Bool) := ∫ y, boolProdVar p
    (fun z ↦ f (Sum.elim x' (Sum.elim y z ∘ eMB.symm) ∘ ePT.symm)) ∂μB _ p
  let φ := siteTerm (east1DParent (4 * r)) p f; rw [← integral_split ePM p]
  rw [show ∫ x, (∫ y, E.indicator (fun x' ↦ boolProdVar p
        (fun z ↦ f (Sum.elim x' z ∘ (finSplitEquiv hb4).symm)))
        (Sum.elim x y ∘ ePM.symm) ∂μB _ p) ∂μB (Fin (j + 1)) p =
      ∫ x, E'.indicator F x ∂μB (Fin (j + 1)) p from int_congr fun x ↦ by
    by_cases hx : x ∈ E'
    · rw [Set.indicator_of_mem hx]; refine int_congr fun y ↦ ?_
      rw [Set.indicator_of_mem ((hE_iff x y).mpr hx)]
      congr 1; ext z; exact congrArg f (finSplit_reassoc hj_b hb4 x y z)
    · rw [Set.indicator_of_notMem hx]
      exact int_zero fun y ↦ Set.indicator_of_notMem (fun h ↦ hx ((hE_iff x y).mp h)) _]
  have h1 : ∫ x, E'.indicator F x ∂μB (Fin (j + 1)) p ≤
      C * ∫ x, ∑ u : Fin (4 * r - (j + 1)), ∫ t,
        EG.indicator (φ (ePT (Sum.inr u))) (Sum.elim x t ∘ ePT.symm) ∂μB _ p ∂μB _ p := by
    rw [← integral_const_mul]; refine int_mono fun x ↦ ?_
    by_cases hx : x ∈ E'
    · rw [Set.indicator_of_mem hx]
      have hltv : F x ≤ boolProdVar p (fun t ↦ f (Sum.elim x t ∘ ePT.symm)) := by
        have hsub := boolProdVar_sum_eq p (fun yz ↦ f (Sum.elim x (yz ∘ eMB.symm) ∘ ePT.symm))
        have hcg := boolProdVar_congr_equiv eMB.symm p (fun t ↦ f (Sum.elim x t ∘ ePT.symm))
        have hnn := boolProdVar_nonneg p
          (fun y ↦ ∫ z, f (Sum.elim x (Sum.elim y z ∘ eMB.symm) ∘ ePT.symm) ∂μB _ p)
        linarith
      have hpoin := (hasEast1DPoincare_iff _ _ _).mp
        (hasEast1DPoincare_mono (by omega : 4 * r - (j + 1) ≤ 3 * r) hP)
        (fun t ↦ f (Sum.elim x t ∘ ePT.symm))
      rw [east1DDirichlet_suffix_of_false hj_4 p f x hx.2] at hpoin
      exact (hltv.trans hpoin).trans_eq (congrArg (C * ·) (Finset.sum_congr rfl fun u _ ↦
        int_congr fun t ↦ (Set.indicator_of_mem ((hEG_iff x t).mpr hx) _).symm))
    · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero fun _ _ ↦ int_zero fun t ↦
          Set.indicator_of_notMem (fun h ↦ hx ((hEG_iff x t).mp h)) _, mul_zero]
  refine h1.trans ?_; rw [bern_integral_sum]
  rw [show ∑ u : Fin (4 * r - (j + 1)), ∫ x, ∫ t,
      EG.indicator (φ (ePT (Sum.inr u))) (Sum.elim x t ∘ ePT.symm) ∂μB _ p ∂μB _ p =
      ∑ u, ∫ η, EG.indicator (φ (ePT (Sum.inr u))) η ∂μB _ p from
    Finset.sum_congr rfl fun u _ ↦ integral_split ePT p _]
  refine mul_le_mul_of_nonneg_left ?_ hC
  let Gterm (i : Fin (4 * r)) := ∫ η, EG.indicator (φ i) η ∂μB _ p
  rw [← Fintype.sum_equiv ePT (fun z ↦ if a + 1 ≤ (ePT z).val then Gterm (ePT z) else 0)
    _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  rw [show ∑ u : Fin (4 * r - (j + 1)), (if a + 1 ≤ (ePT (Sum.inr u)).val then
      Gterm (ePT (Sum.inr u)) else 0) = ∑ u, Gterm (ePT (Sum.inr u)) from
    Finset.sum_congr rfl fun u _ ↦ by
      simp [show a + 1 ≤ (ePT (Sum.inr u)).val by change a + 1 ≤ j + 1 + u.val; omega]]
  exact le_add_of_nonneg_left <| Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact integral_nonneg fun η ↦ Set.indicator_nonneg (fun _ _ ↦ siteTerm_nonneg _ _ _ _ _) η
    · exact le_rfl

/-- **Overlapping block bisection step** (Cancrini–Martinelli–Roberto–Toninelli):
for `1 ≤ K`, `1 ≤ ℓ`, `K * ℓ ≤ 2 * r`, `p < 1`, and `HasEast1DPoincare p (3 * r) C` (`C ≥ 0`),
the Poincaré constant on `Fin (4 * r)` satisfies
`HasEast1DPoincare p (4 * r) (((1 + 1 / K) / (1 - √(p ^ ℓ))) * C)`. -/
theorem hasEast1DPoincare_bisect {r K ℓ : ℕ} (hK : 1 ≤ K) (hℓ : 1 ≤ ℓ)
    (hKℓ : K * ℓ ≤ 2 * r) (p : unitInterval) (hp1 : (p : ℝ) < 1)
    {C : ℝ} (hC : 0 ≤ C) (hP : HasEast1DPoincare p (3 * r) C) :
    HasEast1DPoincare p (4 * r)
      (((1 + 1 / (K : ℝ)) / (1 - Real.sqrt ((p : ℝ) ^ ℓ))) * C) := by
  classical
  have hp_pow_lt : (p : ℝ) ^ ℓ < 1 := pow_lt_one₀ p.2.1 hp1 (by omega)
  have hden_pos : 0 < 1 - Real.sqrt ((p : ℝ) ^ ℓ) :=
    sub_pos.mpr <| (Real.sqrt_lt_sqrt (pow_nonneg p.2.1 ℓ) hp_pow_lt).trans_eq Real.sqrt_one
  rw [hasEast1DPoincare_iff]; intro f
  let φ := siteTerm (east1DParent (4 * r)) p f
  let D : Fin (4 * r) → ℝ := fun i ↦ ∫ η, φ i η ∂μB _ p
  have hD_nn : ∀ i, 0 ≤ D i := fun i ↦ integral_nonneg fun η ↦ siteTerm_nonneg _ _ _ _ η
  have hD_sum : east1DDirichlet p (4 * r) f = ∑ i : Fin (4 * r), D i := rfl
  have hstep : ∀ s : Fin K, (1 - Real.sqrt ((p : ℝ) ^ ℓ)) * boolProdVar p f ≤
      C * (east1DDirichlet p (4 * r) f + ∑ i : Fin (4 * r),
        if r + s.val * ℓ + 1 ≤ i.val ∧ i.val < r + s.val * ℓ + ℓ then D i else 0) := fun s ↦ by
    set a_s := r + s.val * ℓ; set b_s := a_s + ℓ
    have hmul : (s.val + 1) * ℓ ≤ K * ℓ := Nat.mul_le_mul_right ℓ s.isLt
    have hb_le3 : b_s ≤ 3 * r := by
      have : b_s = r + (s.val + 1) * ℓ := by dsimp [b_s, a_s]; ring
      omega
    have hb_le4 : b_s ≤ 4 * r := by omega
    let e := finSplitEquiv hb_le4
    let f' : (Fin b_s ⊕ Fin (4 * r - b_s) → Bool) → ℝ := fun ζ ↦ f (ζ ∘ e.symm)
    let G : Set (Fin b_s → Bool) := {a | ∃ k : Fin ℓ, a ⟨a_s + k.val, by omega⟩ = false}
    have hGc : (μB (Fin b_s) p).real Gᶜ = (p : ℝ) ^ ℓ := by
      have hset : Gᶜ = {a : Fin (a_s + ℓ) → Bool |
          ∀ k : Fin ℓ, a ⟨a_s + k.val, by omega⟩ = true} := by
        ext a; change ¬ (∃ k : Fin ℓ, a ⟨a_s + k.val, by omega⟩ = false) ↔
          ∀ k : Fin ℓ, a ⟨a_s + k.val, by omega⟩ = true
        simp [Bool.not_eq_false]
      rw [hset]; exact measureReal_all_true_suffix p
    have htwo := mul_le_mul_of_nonneg_left
      (twoBlock_boolProdVar_le p G (by rw [hGc]; exact hp_pow_lt) f') hden_pos.le
    rw [hGc, show boolProdVar p f' = boolProdVar p f from
      by simpa [f'] using boolProdVar_congr_equiv e.symm p f,
      ← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul] at htwo
    have hT1 : ∫ b, boolProdVar p (fun a ↦ f' (Sum.elim a b)) ∂μB _ p ≤
        C * ∑ i : Fin (4 * r), if i.val < b_s then D i else 0 := by
      calc _ ≤ ∫ b, C * east1DDirichlet p b_s (fun a ↦ f' (Sum.elim a b)) ∂μB _ p :=
              int_mono fun b ↦ hasEast1DPoincare_mono hb_le3 hP _
        _ = C * ∑ i : Fin b_s, D (e (Sum.inl i)) := by
              rw [integral_const_mul, east1DDirichlet_prefix_eq hb_le4 p f]
        _ = C * ∑ i : Fin (4 * r), if i.val < b_s then D i else 0 := by
              congr 1; rw [← Fintype.sum_equiv e (fun x ↦ if (e x).val < b_s then D (e x) else 0)
                _ (fun _ ↦ rfl), Fintype.sum_sum_type]
              have hL : ∀ i : Fin b_s, (if (e (Sum.inl i)).val < b_s then D (e (Sum.inl i))
                  else 0) = D (e (Sum.inl i)) := fun i ↦ by
                simp [show (e (Sum.inl i)).val < b_s from i.isLt]
              have hR : ∀ j : Fin (4 * r - b_s), (if (e (Sum.inr j)).val < b_s then
                  D (e (Sum.inr j)) else 0) = 0 := fun j ↦ by
                simp [show ¬ (e (Sum.inr j)).val < b_s by change ¬ (b_s + j.val < b_s); omega]
              simp [hL, hR]
    let E : Fin ℓ → Set (Fin b_s → Bool) := fun k ↦
      {a | (∀ m : Fin ℓ, m.val < k.val → a ⟨a_s + m.val, by omega⟩ = true) ∧
           a ⟨a_s + k.val, by omega⟩ = false}
    let EG : Fin ℓ → Set (Fin (4 * r) → Bool) := fun k ↦
      {η | (fun i : Fin b_s ↦ η ⟨i.val, by omega⟩) ∈ E k}
    let vb (a' : Fin b_s → Bool) := boolProdVar p (fun b ↦ f' (Sum.elim a' b))
    have hT2 : ∫ a, G.indicator vb a ∂μB (Fin b_s) p ≤
        C * ∑ i : Fin (4 * r), if a_s + 1 ≤ i.val then D i else 0 := by
      rw [show ∫ a, G.indicator vb a ∂μB (Fin b_s) p =
          ∑ k : Fin ℓ, ∫ a, (E k).indicator vb a ∂μB (Fin b_s) p by
        rw [← bern_integral_sum]
        exact int_congr fun a ↦ leftmost_zero_partition (a := a_s) (ℓ := ℓ) a _]
      calc _ ≤ ∑ k : Fin ℓ, C * ∑ i : Fin (4 * r), if a_s + 1 ≤ i.val then
              ∫ η, (EG k).indicator (φ i) η ∂μB _ p else 0 :=
            Finset.sum_le_sum fun k _ ↦ block_tail_k_bound (by omega) hb_le4 p hC hP f k
        _ = C * ∑ i : Fin (4 * r), if a_s + 1 ≤ i.val then
              ∑ k : Fin ℓ, ∫ η, (EG k).indicator (φ i) η ∂μB _ p else 0 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        _ ≤ C * ∑ i : Fin (4 * r), if a_s + 1 ≤ i.val then D i else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC
            split_ifs
            · rw [← bern_integral_sum]; refine int_mono fun η ↦ ?_
              by_cases hex : ∃ k : Fin ℓ, η ∈ EG k
              · rcases hex with ⟨k₀, hk₀⟩; rw [Finset.sum_eq_single k₀]
                · exact (Set.indicator_of_mem hk₀ _).le
                · intro k _ hne; exact Set.indicator_of_notMem (fun hk ↦ by
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                    · exact absurd (hk₀.1 k hlt) (by rw [hk.2]; decide)
                    · exact absurd (hk.1 k₀ hgt) (by rw [hk₀.2]; decide)) _
                · exact fun h ↦ absurd (Finset.mem_univ k₀) h
              · push Not at hex
                rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _]
                exact siteTerm_nonneg _ _ _ _ _
            · exact le_rfl
    have hcomb : (∑ i : Fin (4 * r), if i.val < b_s then D i else 0) +
        (∑ i : Fin (4 * r), if a_s + 1 ≤ i.val then D i else 0) =
        east1DDirichlet p (4 * r) f +
          ∑ i : Fin (4 * r), if a_s + 1 ≤ i.val ∧ i.val < b_s then D i else 0 := by
      rw [hD_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i.val < b_s <;> by_cases h2 : a_s + 1 ≤ i.val <;> simp [h1, h2]; omega
    rw [← hcomb, mul_add]; exact htwo.trans (add_le_add hT1 hT2)
  have hsumK := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun s _ ↦ hstep s
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsumK
  have hoverlap : ∑ s : Fin K, ∑ i : Fin (4 * r),
      (if r + s.val * ℓ + 1 ≤ i.val ∧ i.val < r + s.val * ℓ + ℓ then D i else 0) ≤
      east1DDirichlet p (4 * r) f := by
    rw [Finset.sum_comm, hD_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hex : ∃ s : Fin K, r + s.val * ℓ + 1 ≤ i.val ∧ i.val < r + s.val * ℓ + ℓ
    · rcases hex with ⟨s₀, hs₀⟩; rw [Finset.sum_eq_single s₀]
      · simp [hs₀]
      · intro s _ hne; split_ifs with hc
        · exfalso; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt <;> nlinarith
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ s₀) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun s _ ↦ by
        split_ifs with hc
        · exact absurd hc.2 (not_lt.mpr (hex s hc.1))
        · rfl]
      exact hD_nn i
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound := hsumK.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hoverlap) hC)
  rw [← mul_le_mul_iff_right₀ (mul_pos hKpos hden_pos)]
  have hr : (K : ℝ) * (1 - Real.sqrt ((p : ℝ) ^ ℓ)) *
      ((((1 + 1 / (K : ℝ)) / (1 - Real.sqrt ((p : ℝ) ^ ℓ))) * C) *
        east1DDirichlet p (4 * r) f) =
      C * ((K : ℝ) * east1DDirichlet p (4 * r) f + east1DDirichlet p (4 * r) f) := by
    field_simp [hKpos.ne', hden_pos.ne']
  rw [hr]; linarith

/-! ### Uniform 1D East spectral gap -/

private def eastScale : ℕ → ℕ | 0 => 60 | n + 1 => 4 * (eastScale n / 3)
private lemma eastScale_ge_60 (n : ℕ) : 60 ≤ eastScale n := by
  induction n with | zero => exact le_rfl | succ n ih => dsimp [eastScale]; omega
private lemma eastScale_step (n : ℕ) : 7 * eastScale n ≤ 6 * eastScale (n + 1) := by
  have := eastScale_ge_60 n; dsimp [eastScale]; omega
private lemma eastScale_ge_add (n : ℕ) : n + 60 ≤ eastScale n := by
  induction n with | zero => exact le_rfl | succ n ih => have := eastScale_step n; omega
private lemma eastScale_real_lb (n : ℕ) : (60 : ℝ) * (7 / 6 : ℝ) ^ n ≤ (eastScale n : ℝ) := by
  induction n with
  | zero => simp [eastScale]
  | succ n ih =>
    have : (7 : ℝ) * (eastScale n : ℝ) ≤ 6 * (eastScale (n + 1) : ℝ) := by
      exact_mod_cast eastScale_step n
    linarith [show (60 : ℝ) * (7 / 6 : ℝ) ^ (n + 1) = (7 / 6 : ℝ) * (60 * (7 / 6 : ℝ) ^ n) by ring]
private lemma sqrt_r_real_lb (n : ℕ) : (15 / 14 : ℝ) ^ n ≤ (Nat.sqrt (eastScale n / 3) : ℝ) := by
  have hge := eastScale_ge_60 n; set r := eastScale n / 3; set s := Nat.sqrt r
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hs2 : r ≤ 4 * (s * s) := by
    have := Nat.lt_succ_sqrt r; have := Nat.mul_le_mul (by omega : s + 1 ≤ 2 * s)
      (by omega : s + 1 ≤ 2 * s); linarith
  have hr_real : (15 : ℝ) * (7 / 6 : ℝ) ^ n ≤ (r : ℝ) := by
    have : (eastScale n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (by omega : eastScale n ≤ 4 * r)
    linarith [eastScale_real_lb n]
  have hpow : ((15 / 14 : ℝ) ^ n) ^ 2 ≤ (7 / 6 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) n
  have hsq_real : (r : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
    simpa [sq] using (by exact_mod_cast hs2 : (r : ℝ) ≤ 4 * ((s * s : ℕ) : ℝ))
  nlinarith [show (0 : ℝ) ≤ (7 / 6 : ℝ) ^ n by positivity,
    show (0 : ℝ) ≤ (15 / 14 : ℝ) ^ n by positivity, Nat.cast_nonneg (α := ℝ) s]
private lemma ell_ge_div_fourteen (n : ℕ) : n / 14 ≤ Nat.sqrt (eastScale n / 3) := by
  have h := one_add_mul_le_pow (a := (1 / 14 : ℝ)) (by norm_num) n
  rw [show (1 : ℝ) + 1 / 14 = 15 / 14 by norm_num] at h
  have hnat : n ≤ 14 * Nat.sqrt (eastScale n / 3) := by
    exact_mod_cast (show (n : ℝ) ≤ 14 * (Nat.sqrt (eastScale n / 3) : ℝ) by
      linarith [sqrt_r_real_lb n])
  omega
private lemma sum_pow_div_fourteen (α : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range (14 * M), α ^ (i / 14) = 14 * ∑ m ∈ Finset.range M, α ^ m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 14 * (M + 1) = 14 * M + 14 by ring, Finset.sum_range_add, ih]
    have h : ∀ x ∈ Finset.range 14, α ^ ((14 * M + x) / 14) = α ^ M := fun x hx ↦ by
      rw [Finset.mem_range] at hx; rw [show (14 * M + x) / 14 = M by omega]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_succ]; ring
private lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀' hpos]
  exact (show 1 ≤ (1 - x) * (1 + 2 * x) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) hpos.le)
/-- **Uniform 1D East Poincaré constant** (Cancrini–Martinelli–Roberto–Toninelli):
for every density `p < 1`, there exists `C > 0` such that `HasEast1DPoincare p L C` holds
uniformly for all system lengths `L : ℕ`. -/
theorem exists_uniform_hasEast1DPoincare (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, ∀ L : ℕ, HasEast1DPoincare p L C := by
  set α := Real.sqrt (p : ℝ); have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hα_lt : α < 1 := (Real.sqrt_lt_sqrt p.2.1 hp1).trans_eq Real.sqrt_one
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hα_lt
  set N₀ := 14 * k₀; set C₀ := (1 - α)⁻¹ ^ (eastScale N₀)
  have hC₀_pos : 0 < C₀ := pow_pos (inv_pos.mpr (sub_pos.mpr hα_lt)) _
  let y (n : ℕ) : ℝ := 1 / (Nat.sqrt (eastScale n / 3) : ℝ)
  let x (n : ℕ) : ℝ := α ^ (Nat.sqrt (eastScale n / 3))
  have hind : ∀ k : ℕ, HasEast1DPoincare p (eastScale (N₀ + k))
      (C₀ * Real.exp (∑ i ∈ Finset.range k, (y (N₀ + i) + 2 * x (N₀ + i)))) := fun k ↦ by
    induction k with
    | zero =>
      rw [Nat.add_zero, Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one]
      exact hasEast1DPoincare_pow p hp1 (eastScale N₀)
    | succ k ih =>
      set n := N₀ + k; set r := eastScale n / 3; set s := Nat.sqrt r
      have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (by have := eastScale_ge_60 n; omega)
      have hC_nn : 0 ≤ C₀ * Real.exp (∑ i ∈ Finset.range k, (y (N₀ + i) + 2 * x (N₀ + i))) :=
        mul_nonneg hC₀_pos.le (Real.exp_nonneg _)
      have hbis := hasEast1DPoincare_bisect hs1 hs1
        ((Nat.sqrt_le r).trans (by have := eastScale_ge_60 n; omega)) p hp1 hC_nn
        (hasEast1DPoincare_mono (by omega : 3 * r ≤ eastScale n) ih)
      have hx_le : x n ≤ 1 / 2 :=
        (pow_le_pow_of_le_one hα_nn hα_lt.le (by have := ell_ge_div_fourteen n; omega)).trans hk₀.le
      have hfac : (1 + 1 / (s : ℝ)) / (1 - Real.sqrt ((p : ℝ) ^ s)) ≤ Real.exp (y n + 2 * x n) := by
        rw [sqrt_pow_eq p.2.1 s, div_eq_mul_inv, Real.exp_add]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (y n)])
          (inv_one_sub_le_exp_two_mul (pow_nonneg hα_nn s) hx_le)
          (inv_nonneg.mpr (by linarith)) (Real.exp_nonneg _)
      rw [show eastScale (N₀ + (k + 1)) = 4 * r from by
        rw [show N₀ + (k + 1) = n + 1 by omega]; rfl, hasEast1DPoincare_iff]; intro f
      refine (hbis f).trans (mul_le_mul_of_nonneg_right ?_ (east1DDirichlet_nonneg p (4 * r) f))
      rw [Finset.sum_range_succ, Real.exp_add]
      have := mul_le_mul_of_nonneg_right hfac hC_nn; linarith
  set B : ℝ := 15 + 28 / (1 - α)
  refine ⟨C₀ * Real.exp B, mul_pos hC₀_pos (Real.exp_pos B), fun L ↦ ?_⟩
  refine hasEast1DPoincare_mono (L₂ := eastScale (N₀ + L))
    (by have := eastScale_ge_add (N₀ + L); omega) ?_
  have hsum_le : ∑ i ∈ Finset.range L, (y (N₀ + i) + 2 * x (N₀ + i)) ≤ B := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hy_sum : ∑ i ∈ Finset.range L, y (N₀ + i) ≤ 15 := by
      calc _ ≤ ∑ i ∈ Finset.range L, (14 / 15 : ℝ) ^ (N₀ + i) := Finset.sum_le_sum fun i _ ↦ by
            rw [show y (N₀ + i) = ((Nat.sqrt (eastScale (N₀ + i) / 3) : ℝ))⁻¹ by simp [y],
              show (14 / 15 : ℝ) ^ (N₀ + i) = ((15 / 14 : ℝ) ^ (N₀ + i))⁻¹ by
                rw [← inv_pow]; norm_num]
            exact inv_anti₀ (by positivity) (sqrt_r_real_lb (N₀ + i))
        _ ≤ ∑ n ∈ Finset.range (N₀ + L), (14 / 15 : ℝ) ^ n := by
            rw [Finset.sum_range_add]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ = 15 * (1 - (14 / 15 : ℝ) ^ (N₀ + L)) := by
            rw [geom_sum_eq (by norm_num : (14 / 15 : ℝ) ≠ 1)]; ring
        _ ≤ 15 := by linarith [show (0 : ℝ) ≤ (14 / 15 : ℝ) ^ (N₀ + L) by positivity]
    have hx_sum : ∑ i ∈ Finset.range L, x (N₀ + i) ≤ 14 / (1 - α) := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
      calc _ ≤ ∑ i ∈ Finset.range L, α ^ ((N₀ + i) / 14) := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_of_le_one hα_nn hα_lt.le (ell_ge_div_fourteen (N₀ + i))
        _ ≤ ∑ n ∈ Finset.range (N₀ + L), α ^ (n / 14) := by
            rw [Finset.sum_range_add]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hα_nn _)
        _ ≤ ∑ n ∈ Finset.range (14 * (N₀ + L)), α ^ (n / 14) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ ↦ pow_nonneg hα_nn _)
        _ = 14 * ∑ m ∈ Finset.range (N₀ + L), α ^ m := sum_pow_div_fourteen α _
        _ = 14 * ((1 - α ^ (N₀ + L)) / (1 - α)) := by
            rw [geom_sum_eq hα_lt.ne]; congr 1
            field_simp [sub_ne_zero.mpr hα_lt.ne, h1α.ne']; ring
        _ ≤ 14 / (1 - α) := by
            have := div_le_div_of_nonneg_right
              (show 1 - α ^ (N₀ + L) ≤ 1 by linarith [pow_nonneg hα_nn (N₀ + L)]) h1α.le
            linarith [show 14 * (1 / (1 - α)) = 14 / (1 - α) by ring]
    linarith [show 2 * (14 / (1 - α)) = 28 / (1 - α) by ring]
  rw [hasEast1DPoincare_iff]; intro f
  exact (hind L f).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hC₀_pos.le)
    (east1DDirichlet_nonneg p (eastScale (N₀ + L)) f)
/-- Canonical uniform spectral gap $\gamma(p) \in [0, 1]$ of the one-dimensional East model on
$\mathbb{N}$. -/
noncomputable def eastInfiniteGap (p : unitInterval) : ℝ :=
  sSup {γ ∈ Set.Icc (0 : ℝ) 1 | ∀ (L : ℕ) (f : (Fin L → Bool) → ℝ),
    γ * boolProdVar p f ≤ east1DDirichlet p L f}
theorem eastInfiniteGap_def (p : unitInterval) :
    eastInfiniteGap p = sSup {γ ∈ Set.Icc (0 : ℝ) 1 | ∀ (L : ℕ) (f : (Fin L → Bool) → ℝ),
      γ * boolProdVar p f ≤ east1DDirichlet p L f} := rfl
private lemma eastGap_mem0 (p : unitInterval) : (0 : ℝ) ∈ {γ ∈ Set.Icc (0 : ℝ) 1 |
    ∀ (L : ℕ) (f : (Fin L → Bool) → ℝ), γ * boolProdVar p f ≤ east1DDirichlet p L f} :=
  ⟨⟨le_rfl, zero_le_one⟩, fun L f ↦ by simpa using east1DDirichlet_nonneg p L f⟩
private lemma eastGap_bdd (p : unitInterval) : BddAbove {γ ∈ Set.Icc (0 : ℝ) 1 |
    ∀ (L : ℕ) (f : (Fin L → Bool) → ℝ), γ * boolProdVar p f ≤ east1DDirichlet p L f} :=
  ⟨1, fun _ hγ ↦ hγ.1.2⟩
/-- The uniform 1D East spectral gap is nonnegative. -/
theorem eastInfiniteGap_nonneg (p : unitInterval) : 0 ≤ eastInfiniteGap p :=
  le_csSup (eastGap_bdd p) (eastGap_mem0 p)
/-- The uniform 1D East spectral gap is at most `1`. -/
theorem eastInfiniteGap_le_one (p : unitInterval) : eastInfiniteGap p ≤ 1 :=
  csSup_le (Set.nonempty_of_mem (eastGap_mem0 p)) (fun _ hγ ↦ hγ.1.2)
/-- Strict positivity of the uniform 1D East spectral gap for every `p < 1`. -/
theorem eastInfiniteGap_pos (p : unitInterval) (hp1 : (p : ℝ) < 1) : 0 < eastInfiniteGap p := by
  obtain ⟨C, hCpos, hC⟩ := exists_uniform_hasEast1DPoincare p hp1
  let γ₀ := min 1 C⁻¹; have hγ₀_pos : 0 < γ₀ := lt_min zero_lt_one (inv_pos.mpr hCpos)
  refine hγ₀_pos.trans_le (le_csSup (eastGap_bdd p) ⟨⟨hγ₀_pos.le, min_le_left _ _⟩, fun L f ↦ ?_⟩)
  have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) C⁻¹) (boolProdVar_nonneg p f)
  have h2 := mul_le_mul_of_nonneg_left (hC L f) (inv_nonneg.mpr hCpos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at h2; exact h1.trans h2
/-- Uniform 1D East spectral gap inequality for every length `L : ℕ` and observable `f`. -/
theorem eastInfiniteGap_mul_boolProdVar_le (p : unitInterval) (L : ℕ) (f : (Fin L → Bool) → ℝ) :
    eastInfiniteGap p * boolProdVar p f ≤ east1DDirichlet p L f := by
  by_cases hv : boolProdVar p f = 0
  · rw [hv, mul_zero]; exact east1DDirichlet_nonneg p L f
  · have hv_pos : 0 < boolProdVar p f := lt_of_le_of_ne (boolProdVar_nonneg p f) (Ne.symm hv)
    exact (le_div_iff₀ hv_pos).mp <| csSup_le (Set.nonempty_of_mem (eastGap_mem0 p)) fun _ hγ ↦
      (le_div_iff₀ hv_pos).mpr (hγ.2 L f)
/-- Uniform 1D East Poincaré inequality with constant `(eastInfiniteGap p)⁻¹` for `p < 1`. -/
theorem hasEast1DPoincare_inv_eastInfiniteGap (p : unitInterval) (hp1 : (p : ℝ) < 1) (L : ℕ) :
    HasEast1DPoincare p L (eastInfiniteGap p)⁻¹ := by
  have hg_pos := eastInfiniteGap_pos p hp1; rw [hasEast1DPoincare_iff]; intro f
  have h := mul_le_mul_of_nonneg_left (eastInfiniteGap_mul_boolProdVar_le p L f)
    (inv_nonneg.mpr hg_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul] at h

/-! ### General finite rooted-forest / spanning-tree comparison -/

section ForestHelpers
variable {V : Type*} {par : V → Option V}
private noncomputable def parentDepth (par : V → Option V)
    (hwf : WellFounded (fun u v : V ↦ par v = some u)) : V → ℕ :=
  hwf.fix fun v rec ↦ match h : par v with | none => 0 | some u => rec u h + 1
private lemma parentDepth_none (hwf : WellFounded (fun u v : V ↦ par v = some u)) {v : V}
    (hv : par v = none) : parentDepth par hwf v = 0 := by
  unfold parentDepth; rw [WellFounded.fix_eq]; split <;> simp_all
private lemma parentDepth_some (hwf : WellFounded (fun u v : V ↦ par v = some u)) {v u : V}
    (hv : par v = some u) : parentDepth par hwf v = parentDepth par hwf u + 1 := by
  unfold parentDepth; rw [WellFounded.fix_eq]; split
  · simp_all
  · rename_i u' h'; cases Option.some.inj (h'.symm.trans hv); rfl
private lemma parentDepth_surj_le (hwf : WellFounded (fun u v : V ↦ par v = some u)) :
    ∀ v : V, ∀ k ≤ parentDepth par hwf v, ∃ w : V, parentDepth par hwf w = k := by
  intro v; induction v using hwf.induction with
  | h v ih =>
    intro k hk; by_cases heq : k = parentDepth par hwf v
    · exact ⟨v, heq.symm⟩
    · cases hp : par v with
      | none => have := parentDepth_none hwf hp; omega
      | some u => have := parentDepth_some hwf hp; exact ih u hp k (by omega)
private lemma parentDepth_injective (hwf : WellFounded (fun u v : V ↦ par v = some u))
    (hinj : Function.Injective par) : Function.Injective (parentDepth par hwf) := by
  suffices h : ∀ d v₁ v₂, parentDepth par hwf v₁ = d → parentDepth par hwf v₂ = d → v₁ = v₂ from
    fun _ _ heq ↦ h _ _ _ rfl heq.symm
  intro d; induction d with
  | zero =>
    intro v₁ v₂ h1 h2
    have hp : ∀ v, parentDepth par hwf v = 0 → par v = none := fun v hv ↦ by
      cases h : par v with | none => rfl | some _ => rw [parentDepth_some hwf h] at hv; omega
    exact hinj ((hp v₁ h1).trans (hp v₂ h2).symm)
  | succ k ih =>
    intro v₁ v₂ h1 h2
    cases hp1 : par v₁ with
    | none => rw [parentDepth_none hwf hp1] at h1; omega
    | some u₁ => cases hp2 : par v₂ with
      | none => rw [parentDepth_none hwf hp2] at h2; omega
      | some u₂ =>
        rw [parentDepth_some hwf hp1] at h1; rw [parentDepth_some hwf hp2] at h2
        exact hinj (by rw [hp1, hp2, ih u₁ u₂ (by omega) (by omega)])
private lemma forest_injective_case [Fintype V] (hwf : WellFounded (fun u v : V ↦ par v = some u))
    (hinj : Function.Injective par) (p : unitInterval) (f : (V → Bool) → ℝ) :
    eastInfiniteGap p * boolProdVar p f ≤ eastTreeDirichlet par p f := by
  set n := Fintype.card V; have hd_inj := parentDepth_injective hwf hinj
  have hd_lt : ∀ v : V, parentDepth par hwf v < n := fun v ↦ by
    by_contra hge; push Not at hge
    choose g hg using fun k : Fin (n + 1) ↦ parentDepth_surj_le hwf v k.val (by omega)
    have hle := Fintype.card_le_of_injective g fun k₁ k₂ h ↦ by ext; rw [← hg k₁, ← hg k₂, h]
    simp [n] at hle
  let e : V ≃ Fin n := Equiv.ofBijective (fun v ↦ ⟨parentDepth par hwf v, hd_lt v⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hd_inj (congrArg Fin.val h), by simp [n]⟩
  have hpar_e : ∀ x : V, east1DParent n (e x) = (par x).map e := fun x ↦ by
    cases hp : par x with
    | none =>
      have h0 : (e x).val = 0 := parentDepth_none hwf hp
      cases hx : e x with | mk xv _ => cases (by simpa [hx] using h0 : xv = 0); rfl
    | some u =>
      have hs : (e x).val = (e u).val + 1 := parentDepth_some hwf hp
      cases hx : e x with | mk xv _ =>
        have : xv = (e u).val + 1 := by simpa [hx] using hs
        subst this; simp only [east1DParent_def, Option.map_some]
  have hd := eastTreeDirichlet_congr_equiv e par (east1DParent n) hpar_e p f
  rw [← boolProdVar_congr_equiv e p f]
  simpa [east1DDirichlet_def, hd] using eastInfiniteGap_mul_boolProdVar_le p n (fun ζ ↦ f (ζ ∘ e))
private lemma desc_disjoint (hwf : WellFounded (fun u v : V ↦ par v = some u)) {w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (hpar : par w₁ = par w₂) :
    ∀ x : V, ¬ (Relation.ReflTransGen (fun u v ↦ par v = some u) w₁ x ∧
      Relation.ReflTransGen (fun u v ↦ par v = some u) w₂ x) := by
  let R : V → V → Prop := fun u v ↦ par v = some u
  have hlin : ∀ x : V, Relation.ReflTransGen R w₁ x → Relation.ReflTransGen R w₂ x →
      Relation.ReflTransGen R w₁ w₂ ∨ Relation.ReflTransGen R w₂ w₁ := fun x ↦ by
    induction x using hwf.induction with
    | h x ih =>
      intro h1 h2
      rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨u, h1', hu⟩
      · exact Or.inr h2
      · rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨v, h2', hv⟩
        · exact Or.inl h1
        · cases Option.some.inj (hu.symm.trans hv); exact ih u hu h1' h2'
  have hno : ∀ {a b : V}, a ≠ b → par a = par b → ¬ Relation.ReflTransGen R a b :=
    fun hab hpab hd ↦ by
      rcases Relation.ReflTransGen.cases_tail hd with rfl | ⟨u, h1, hu⟩
      · exact hab rfl
      · exact hwf.transGen.irrefl.irrefl u (Relation.TransGen.head' (by rw [hpab]; exact hu) h1)
  exact fun x ⟨h1, h2⟩ ↦ (hlin x h1 h2).elim (hno hne hpar) (hno hne.symm hpar.symm)
private def restrictParent (par : V → Option V) {P : V → Prop}
    (hc : ∀ y x, P y → par y = some x → P x) (y : {v : V // P v}) : Option {v : V // P v} :=
  match h : par y.1 with | none => none | some x => some ⟨x, hc y.1 x y.2 h⟩
private lemma restrictParent_none {P : V → Prop} (hc : ∀ y x, P y → par y = some x → P x)
    {y : {v : V // P v}} (hp : par y.1 = none) : restrictParent par hc y = none := by
  unfold restrictParent; split <;> simp_all
private lemma restrictParent_some {P : V → Prop} (hc : ∀ y x, P y → par y = some x → P x)
    {y : {v : V // P v}} {u : V} (hp : par y.1 = some u) :
    restrictParent par hc y = some ⟨u, hc y.1 u y.2 hp⟩ := by
  unfold restrictParent; split
  · simp_all
  · rename_i x h'; cases Option.some.inj (h'.symm.trans hp); rfl
private lemma restrictParent_wf {P : V → Prop} (hwf : WellFounded (fun u v : V ↦ par v = some u))
    (hc : ∀ y x, P y → par y = some x → P x) :
    WellFounded (fun u v : {v : V // P v} ↦ restrictParent par hc v = some u) :=
  Subrelation.wf (fun {u v} h ↦ by
    cases hp : par v.1 with
    | none => rw [restrictParent_none hc hp] at h; cases h
    | some _ => rw [restrictParent_some hc hp] at h; cases h; exact hp)
    (InvImage.wf Subtype.val hwf)
private lemma eastTreeFac_restrictParent {P : V → Prop} (hc : ∀ y x, P y → par y = some x → P x)
    (x : {v : V // P v}) (a : {v : V // P v} → Bool) (η : V → Bool)
    (hagree : ∀ z : {v : V // P v}, η z.1 = a z) :
    eastTreeFac (restrictParent par hc) x a = eastTreeFac par x.1 η := by
  cases hp : par x.1 with
  | none => rw [eastTreeFac_none (restrictParent_none hc hp), eastTreeFac_none hp]
  | some u =>
    rw [eastTreeFac_def, eastTreeFac_def, restrictParent_some hc hp, hp]
    simp only [hagree ⟨u, hc x.1 u x.2 hp⟩]
private def splitSub {α : Type*} (P : α → Prop) [DecidablePred P] :
    {x : α // ¬ P x} ⊕ {x : α // P x} ≃ α where
  toFun | Sum.inl x => x.1 | Sum.inr x => x.1
  invFun a := if h : P a then Sum.inr ⟨a, h⟩ else Sum.inl ⟨a, h⟩
  left_inv x := by cases x with | inl y => simp [y.2] | inr y => simp [y.2]
  right_inv a := by by_cases h : P a <;> simp [h]
end ForestHelpers
private lemma forest_mid_site_eq {V S₁ M S₂ T₁ T₂ : Type*}
    [Finite S₁] [Finite M] [Finite S₂] [Finite T₁]
    (e₁ : T₁ ⊕ S₂ ≃ V) (e₂ : S₁ ⊕ T₂ ≃ V) (eT₁ : S₁ ⊕ M ≃ T₁) (eT₂ : M ⊕ S₂ ≃ T₂)
    (hjoin : ∀ (η₁ : S₁ → Bool) (ηM : M → Bool) (η₂ : S₂ → Bool),
      Sum.elim (Sum.elim η₁ ηM ∘ eT₁.symm) η₂ ∘ e₁.symm =
        Sum.elim η₁ (Sum.elim ηM η₂ ∘ eT₂.symm) ∘ e₂.symm)
    (par : V → Option V) (par₁ : T₁ → Option T₁) (par₂ : T₂ → Option T₂)
    (p : unitInterval) (f : (V → Bool) → ℝ) (x : M)
    (hx_eq : e₁ (Sum.inl (eT₁ (Sum.inr x))) = e₂ (Sum.inr (eT₂ (Sum.inl x))))
    (hfac₁ : ∀ a b, eastTreeFac par₁ (eT₁ (Sum.inr x)) a =
      eastTreeFac par (e₁ (Sum.inl (eT₁ (Sum.inr x)))) (Sum.elim a b ∘ e₁.symm))
    (hfac₂ : ∀ η₁ c, eastTreeFac par₂ (eT₂ (Sum.inl x)) c =
      eastTreeFac par (e₂ (Sum.inr (eT₂ (Sum.inl x)))) (Sum.elim η₁ c ∘ e₂.symm)) :
    let g : (T₁ → Bool) → ℝ := fun a ↦ ∫ b, f (Sum.elim a b ∘ e₁.symm) ∂μB S₂ p
    let h : (S₁ → Bool) → (T₂ → Bool) → ℝ := fun η₁ c ↦
      f (Sum.elim η₁ c ∘ e₂.symm) - g (Sum.elim η₁ (fun m : M ↦ c (eT₂ (Sum.inl m))) ∘ eT₁.symm)
    (∫ a, siteTerm par₁ p g (eT₁ (Sum.inr x)) a ∂μB T₁ p) +
    (∫ η₁, ∫ c, siteTerm par₂ p (h η₁) (eT₂ (Sum.inl x)) c ∂μB T₂ p ∂μB S₁ p) =
      ∫ η, siteTerm par p f (e₁ (Sum.inl (eT₁ (Sum.inr x)))) η ∂μB V p := by
  intro g h; set x1 := eT₁ (Sum.inr x); set x2 := eT₂ (Sum.inl x); set xv := e₁ (Sum.inl x1)
  have hpart2 : (∫ η₁, ∫ c, siteTerm par₂ p (h η₁) x2 c ∂μB T₂ p ∂μB S₁ p) =
      ∫ a, ∫ b, eastTreeFac par xv (Sum.elim a b ∘ e₁.symm) * (p : ℝ) * (1 - (p : ℝ)) *
        ((f (setCoord (Sum.elim a b ∘ e₁.symm) xv true) -
          f (setCoord (Sum.elim a b ∘ e₁.symm) xv false)) -
         (g (setCoord a x1 true) - g (setCoord a x1 false))) ^ 2 ∂μB S₂ p ∂μB T₁ p := by
    rw [← integral_split eT₁ p]; refine int_congr fun η₁ ↦ ?_; rw [← integral_split eT₂ p]
    refine int_congr fun ηM ↦ int_congr fun η₂ ↦ ?_
    let av := Sum.elim η₁ ηM ∘ eT₁.symm; let cv := Sum.elim ηM η₂ ∘ eT₂.symm
    have hsc_f : ∀ b : Bool, Sum.elim η₁ (setCoord cv x2 b) ∘ e₂.symm =
        setCoord (Sum.elim av η₂ ∘ e₁.symm) xv b := fun b ↦ by
      rw [setCoord_join_inr e₂, ← hx_eq, ← hjoin η₁ ηM η₂]
    have hsc_g : ∀ b : Bool, Sum.elim η₁ (fun m : M ↦ setCoord cv x2 b (eT₂ (Sum.inl m))) ∘
        eT₁.symm = setCoord av x1 b := fun b ↦ by
      rw [show (fun m : M ↦ setCoord cv x2 b (eT₂ (Sum.inl m))) = setCoord ηM x b by
        ext m; by_cases hm : m = x
        · subst hm; simp [x2]
        · rw [setCoord_of_ne _ _ (fun h ↦ hm (Sum.inl.inj (eT₂.injective h))),
            setCoord_of_ne _ _ hm]; simp [cv]]; exact setCoord_join_inr eT₁ η₁ ηM x b
    dsimp only [siteTerm, h]
    rw [show eastTreeFac par₂ x2 cv = eastTreeFac par xv (Sum.elim av η₂ ∘ e₁.symm) by
        rw [hfac₂ η₁ cv, ← hx_eq, hjoin η₁ ηM η₂],
      boolSiteVar_def, hsc_f true, hsc_f false, hsc_g true, hsc_g false]; ring
  rw [hpart2, ← int_add]
  refine (int_congr fun a ↦ ?_).trans (integral_split e₁ p (siteTerm par p f xv))
  let Δ (b : S₂ → Bool) : ℝ :=
    f (setCoord (Sum.elim a b ∘ e₁.symm) xv true) - f (setCoord (Sum.elim a b ∘ e₁.symm) xv false)
  have hmeanΔ : ∫ b, Δ b ∂μB S₂ p = g (setCoord a x1 true) - g (setCoord a x1 false) := by
    dsimp only [g, Δ]; rw [← int_sub]
    exact int_congr fun b ↦ by rw [setCoord_join_inl e₁, setCoord_join_inl e₁]
  have hvarΔ := boolProdVar_eq_integral_sq_sub_sq p Δ; rw [boolProdVar_def, hmeanΔ] at hvarΔ
  have hfc : ∀ b, eastTreeFac par xv (Sum.elim a b ∘ e₁.symm) = eastTreeFac par₁ x1 a :=
    fun b ↦ (hfac₁ a b).symm
  rw [show ∫ b, eastTreeFac par xv (Sum.elim a b ∘ e₁.symm) * (p : ℝ) * (1 - (p : ℝ)) *
        (Δ b - (g (setCoord a x1 true) - g (setCoord a x1 false))) ^ 2 ∂μB S₂ p =
      eastTreeFac par₁ x1 a * ((p : ℝ) * (1 - (p : ℝ))) *
        ((∫ b, Δ b ^ 2 ∂μB S₂ p) - (g (setCoord a x1 true) - g (setCoord a x1 false)) ^ 2) by
      simp_rw [hfc, mul_assoc]; rw [integral_const_mul, integral_const_mul, integral_const_mul,
        hvarΔ],
    show ∫ b, siteTerm par p f xv (Sum.elim a b ∘ e₁.symm) ∂μB S₂ p =
      eastTreeFac par₁ x1 a * ((p : ℝ) * (1 - (p : ℝ))) * ∫ b, Δ b ^ 2 ∂μB S₂ p by
      simp_rw [siteTerm, hfc, boolSiteVar_def, mul_assoc]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]]
  dsimp only [siteTerm]; rw [boolSiteVar_def]; ring

private lemma eastTreeDirichlet_comparison_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ (par : V → Option V), WellFounded (fun u v : V ↦ par v = some u) →
      ∀ (p : unitInterval) (f : (V → Bool) → ℝ),
        eastInfiniteGap p * boolProdVar p f ≤ eastTreeDirichlet par p f := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard par hwf p f; classical
    by_cases hinj : Function.Injective par
    · exact forest_injective_case hwf hinj p f
    · rcases (by simpa [Function.Injective] using hinj : ∃ w₁ w₂ : V, par w₁ = par w₂ ∧ w₁ ≠ w₂)
        with ⟨w₁, w₂, hpar_eq, hne⟩
      let desc (w x : V) : Prop := Relation.ReflTransGen (fun u v ↦ par v = some u) w x
      have hdisj := desc_disjoint hwf hne hpar_eq
      let S₁ := {x : V // desc w₁ x}; let S₂ := {x : V // desc w₂ x}
      let M := {x : V // ¬ desc w₁ x ∧ ¬ desc w₂ x}
      let T₁ := {x : V // ¬ desc w₂ x}; let T₂ := {x : V // ¬ desc w₁ x}
      have hc : ∀ w y x : V, ¬ desc w y → par y = some x → ¬ desc w x :=
        fun _ _ _ hy hpx hx ↦ hy (Relation.ReflTransGen.tail hx hpx)
      let par₁ := restrictParent par (hc w₂); let par₂ := restrictParent par (hc w₁)
      let e₁ : T₁ ⊕ S₂ ≃ V := splitSub (desc w₂)
      let e₂ : S₁ ⊕ T₂ ≃ V := (Equiv.sumComm _ _).trans (splitSub (desc w₁))
      let eT₁ : S₁ ⊕ M ≃ T₁ :=
        ⟨fun | Sum.inl x => ⟨x.1, fun h2 ↦ hdisj x.1 ⟨x.2, h2⟩⟩ | Sum.inr x => ⟨x.1, x.2.2⟩,
         fun y ↦ if h : desc w₁ y.1 then Sum.inl ⟨y.1, h⟩ else Sum.inr ⟨y.1, h, y.2⟩,
         fun x ↦ by cases x with | inl y => simp [y.2] | inr y => simp [y.2.1],
         fun y ↦ by by_cases h : desc w₁ y.1 <;> simp [h]⟩
      let eT₂ : M ⊕ S₂ ≃ T₂ :=
        ⟨fun | Sum.inl x => ⟨x.1, x.2.1⟩ | Sum.inr x => ⟨x.1, fun h1 ↦ hdisj x.1 ⟨h1, x.2⟩⟩,
         fun y ↦ if h : desc w₂ y.1 then Sum.inr ⟨y.1, h⟩ else Sum.inl ⟨y.1, y.2, h⟩,
         fun x ↦ by cases x with | inl y => simp [y.2.2] | inr y => simp [y.2],
         fun y ↦ by by_cases h : desc w₂ y.1 <;> simp [h]⟩
      have hjoin : ∀ (η₁ : S₁ → Bool) (ηM : M → Bool) (η₂ : S₂ → Bool),
          Sum.elim (Sum.elim η₁ ηM ∘ eT₁.symm) η₂ ∘ e₁.symm =
            Sum.elim η₁ (Sum.elim ηM η₂ ∘ eT₂.symm) ∘ e₂.symm := fun η₁ ηM η₂ ↦ by
        ext v; by_cases h1 : desc w₁ v
        · change Sum.elim _ η₂ (e₁.symm (e₁ (Sum.inl (eT₁ (Sum.inl ⟨v, h1⟩))))) =
            Sum.elim η₁ _ (e₂.symm (e₂ (Sum.inl ⟨v, h1⟩))); simp
        · by_cases h2 : desc w₂ v
          · change Sum.elim _ η₂ (e₁.symm (e₁ (Sum.inr ⟨v, h2⟩))) =
              Sum.elim η₁ _ (e₂.symm (e₂ (Sum.inr (eT₂ (Sum.inr ⟨v, h2⟩))))); simp
          · change Sum.elim _ η₂ (e₁.symm (e₁ (Sum.inl (eT₁ (Sum.inr ⟨v, h1, h2⟩))))) =
              Sum.elim η₁ _ (e₂.symm (e₂ (Sum.inr (eT₂ (Sum.inl ⟨v, h1, h2⟩))))); simp
      let g : (T₁ → Bool) → ℝ := fun a ↦ ∫ b : S₂ → Bool, f (Sum.elim a b ∘ e₁.symm) ∂μB S₂ p
      let h : (S₁ → Bool) → (T₂ → Bool) → ℝ := fun η₁ c ↦
        f (Sum.elim η₁ c ∘ e₂.symm) - g (Sum.elim η₁ (fun m : M ↦ c (eT₂ (Sum.inl m))) ∘ eT₁.symm)
      have hvar_split : boolProdVar p f =
          boolProdVar p g + ∫ η₁ : S₁ → Bool, boolProdVar p (h η₁) ∂μB S₁ p := by
        rw [← boolProdVar_congr_equiv e₁.symm p f, boolProdVar_sum_eq]; congr 1
        rw [← integral_split eT₁ p]; refine int_congr fun η₁ ↦ ?_
        have heq_h : ∀ ηM η₂, h η₁ (Sum.elim ηM η₂ ∘ eT₂.symm) =
            f (Sum.elim (Sum.elim η₁ ηM ∘ eT₁.symm) η₂ ∘ e₁.symm) -
              g (Sum.elim η₁ ηM ∘ eT₁.symm) := fun ηM η₂ ↦ by
          dsimp only [h]; rw [show (fun m : M ↦ (Sum.elim ηM η₂ ∘ eT₂.symm) (eT₂ (Sum.inl m))) =
            ηM by ext m; simp, hjoin η₁ ηM η₂]
        symm; rw [← boolProdVar_congr_equiv eT₂.symm p (h η₁), boolProdVar_sum_eq,
          show (fun ηM ↦ ∫ η₂, h η₁ (Sum.elim ηM η₂ ∘ eT₂.symm) ∂μB S₂ p) = fun _ ↦ 0 from
            funext fun ηM ↦ by simp_rw [heq_h ηM, int_sub]; simp [g],
          boolProdVar_const, zero_add]
        exact int_congr fun ηM ↦ by
          simpa only [heq_h ηM] using boolProdVar_sub_const p _ (g (Sum.elim η₁ ηM ∘ eT₁.symm))
      have hfac₁ : ∀ (x : T₁) a b, eastTreeFac par₁ x a =
          eastTreeFac par x.1 (Sum.elim a b ∘ e₁.symm) := fun x a b ↦
        eastTreeFac_restrictParent (hc w₂) x a _ fun z ↦ by
          rw [show z.1 = e₁ (Sum.inl z) from rfl]; simp
      have hfac₂ : ∀ (x : T₂) η₁ c, eastTreeFac par₂ x c =
          eastTreeFac par x.1 (Sum.elim η₁ c ∘ e₂.symm) := fun x η₁ c ↦
        eastTreeFac_restrictParent (hc w₁) x c _ fun z ↦ by
          rw [show z.1 = e₂ (Sum.inr z) from rfl]; simp
      let DV (x : V) := ∫ η, siteTerm par p f x η ∂μB V p
      let D₁ (x : T₁) := ∫ a, siteTerm par₁ p g x a ∂μB T₁ p
      let D₂ (x : T₂) := ∫ η₁, ∫ c, siteTerm par₂ p (h η₁) x c ∂μB T₂ p ∂μB S₁ p
      have hD_S₁ : ∀ x : S₁, D₁ (eT₁ (Sum.inl x)) ≤ DV x.1 := fun x ↦ by
        let xT : T₁ := eT₁ (Sum.inl x)
        refine (int_mono fun a ↦ ?_).trans_eq (integral_split e₁ p (siteTerm par p f x.1))
        have hs : g (setCoord a xT true) - g (setCoord a xT false) =
            ∫ b, (f (setCoord (Sum.elim a b ∘ e₁.symm) x.1 true) -
              f (setCoord (Sum.elim a b ∘ e₁.symm) x.1 false)) ∂μB S₂ p := by
          dsimp only [g]; rw [← int_sub]
          exact int_congr fun b ↦ by rw [setCoord_join_inl e₁, setCoord_join_inl e₁]; rfl
        have hjs := sq_integral_le_integral_sq p (fun b : S₂ → Bool ↦
          f (setCoord (Sum.elim a b ∘ e₁.symm) x.1 true) -
            f (setCoord (Sum.elim a b ∘ e₁.symm) x.1 false))
        dsimp only [siteTerm]; rw [boolSiteVar_def, hs]
        simp_rw [show ∀ b, eastTreeFac par x.1 (Sum.elim a b ∘ e₁.symm) = eastTreeFac par₁ xT a from
          fun b ↦ (hfac₁ xT a b).symm, boolSiteVar_def]
        rw [integral_const_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjs
          (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))) (eastTreeFac_nonneg _ _ _)
      have hD_S₂ : ∀ x : S₂, D₂ (eT₂ (Sum.inr x)) = DV x.1 := fun x ↦ by
        let xT : T₂ := eT₂ (Sum.inr x)
        rw [show DV x.1 = ∫ η₁, ∫ c, siteTerm par p f x.1 (Sum.elim η₁ c ∘ e₂.symm)
          ∂μB T₂ p ∂μB S₁ p from (integral_split e₂ p _).symm]
        refine int_congr fun η₁ ↦ int_congr fun c ↦ ?_
        dsimp only [siteTerm]; rw [hfac₂ xT η₁ c]; congr 1
        rw [boolSiteVar_def, boolSiteVar_def]; congr 2
        have hgm : ∀ b : Bool, (fun m : M ↦ setCoord c xT b (eT₂ (Sum.inl m))) =
            fun m : M ↦ c (eT₂ (Sum.inl m)) := fun b ↦
          funext fun m ↦ setCoord_of_ne c b (fun hm ↦ by cases eT₂.injective hm)
        dsimp only [h]; rw [hgm true, hgm false, setCoord_join_inr e₂, setCoord_join_inr e₂,
          show e₂ (Sum.inr xT) = x.1 from rfl]; ring
      have hdir_le : eastTreeDirichlet par₁ p g +
          ∫ η₁, eastTreeDirichlet par₂ p (h η₁) ∂μB S₁ p ≤ eastTreeDirichlet par p f := by
        rw [show eastTreeDirichlet par₁ p g = ∑ x : T₁, D₁ x from rfl,
          ← Fintype.sum_equiv eT₁ (fun x ↦ D₁ (eT₁ x)) _ (fun _ ↦ rfl), Fintype.sum_sum_type,
          show ∫ η₁, eastTreeDirichlet par₂ p (h η₁) ∂μB S₁ p =
              (∑ x : M, D₂ (eT₂ (Sum.inl x))) + ∑ x : S₂, D₂ (eT₂ (Sum.inr x)) by
            rw [show ∫ η₁, eastTreeDirichlet par₂ p (h η₁) ∂μB S₁ p = ∑ x : T₂, D₂ x from
                bern_integral_sum p _,
              ← Fintype.sum_equiv eT₂ (fun x ↦ D₂ (eT₂ x)) _ (fun _ ↦ rfl), Fintype.sum_sum_type],
          show eastTreeDirichlet par p f =
              (∑ x : S₁, DV x.1) + (∑ x : M, DV x.1) + ∑ x : S₂, DV x.1 by
            change ∑ x : V, DV x = _
            rw [← Fintype.sum_equiv e₁ (fun x ↦ DV (e₁ x)) _ (fun _ ↦ rfl), Fintype.sum_sum_type,
              ← Fintype.sum_equiv eT₁ (fun x ↦ DV (eT₁ x).1) _ (fun _ ↦ rfl),
              Fintype.sum_sum_type]; rfl]
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun (x : S₁) _ ↦ hD_S₁ x
        have h2 : (∑ x : M, D₁ (eT₁ (Sum.inr x))) + ∑ x : M, D₂ (eT₂ (Sum.inl x)) =
            ∑ x : M, DV x.1 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ forest_mid_site_eq e₁ e₂ eT₁ eT₂ hjoin par par₁ par₂
            p f x rfl (hfac₁ (eT₁ (Sum.inr x))) (hfac₂ (eT₂ (Sum.inl x)))
        have h3 := Finset.sum_congr (s₁ := Finset.univ) rfl fun (x : S₂) _ ↦ hD_S₂ x
        linarith
      have hcard_lt : ∀ w : V, Fintype.card {x : V // ¬ desc w x} < n := fun w ↦ by
        rw [← hcard]; exact Fintype.card_subtype_lt (not_not.mpr Relation.ReflTransGen.refl)
      have hih₁ := ih _ (hcard_lt w₂) rfl par₁ (restrictParent_wf hwf (hc w₂)) p g
      have hih₂ : eastInfiniteGap p * ∫ η₁, boolProdVar p (h η₁) ∂μB S₁ p ≤
          ∫ η₁, eastTreeDirichlet par₂ p (h η₁) ∂μB S₁ p := by
        rw [← integral_const_mul]
        exact int_mono fun η₁ ↦ ih _ (hcard_lt w₁) rfl par₂ (restrictParent_wf hwf (hc w₁)) p _
      rw [hvar_split, mul_add]; exact (add_le_add hih₁ hih₂).trans hdir_le

/-- **Rooted-forest / spanning-tree spectral gap comparison** (Chleboun–Faggionato–Martinelli):
for any finite vertex set `V` and well-founded parent map `par : V → Option V` (representing a
finite rooted forest), the East Dirichlet form dominates the Bernoulli product variance with the
universal 1D spectral gap `eastInfiniteGap p`. -/
theorem eastInfiniteGap_mul_boolProdVar_le_eastTreeDirichlet {V : Type*} [Fintype V]
    (par : V → Option V) (hwf : WellFounded (fun u v : V ↦ par v = some u))
    (p : unitInterval) (f : (V → Bool) → ℝ) :
    eastInfiniteGap p * boolProdVar p f ≤ eastTreeDirichlet par p f :=
  eastTreeDirichlet_comparison_aux (Fintype.card V) rfl par hwf p f
/-- Rooted-forest East Poincaré inequality with constant `(eastInfiniteGap p)⁻¹` for `p < 1`. -/
theorem hasEastTreePoincare_inv_eastInfiniteGap {V : Type*} [Fintype V] (par : V → Option V)
    (hwf : WellFounded (fun u v : V ↦ par v = some u)) (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    HasEastTreePoincare par p (eastInfiniteGap p)⁻¹ := by
  have hg_pos := eastInfiniteGap_pos p hp1; rw [hasEastTreePoincare_iff]; intro f
  have h := mul_le_mul_of_nonneg_left
    (eastInfiniteGap_mul_boolProdVar_le_eastTreeDirichlet par hwf p f) (inv_nonneg.mpr hg_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul] at h

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private lemma sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) : ∑ η : Fin 2 → Bool, g η =
    g (fun _ ↦ true) + g (fun i ↦ decide (i = 0)) +
      g (fun i ↦ decide (i = 1)) + g (fun _ ↦ false) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun p i ↦ if i = 0 then p.1 else p.2, fun η ↦ (η 0, η 1),
     fun _ ↦ by ext <;> simp, fun _ ↦ by ext i; fin_cases i <;> simp⟩
  rw [← Fintype.sum_equiv e (fun p ↦ g (e p)) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [show e (true, true) = fun _ ↦ true by ext i; fin_cases i <;> rfl,
    show e (true, false) = fun i ↦ decide (i = 0) by ext i; fin_cases i <;> rfl,
    show e (false, true) = fun i ↦ decide (i = 1) by ext i; fin_cases i <;> rfl,
    show e (false, false) = fun _ ↦ false by ext i; fin_cases i <;> rfl]; ring
private lemma bernW_halfUnit_fin2 (η : Fin 2 → Bool) : bernW halfUnit η = 1 / 4 := by
  simp only [bernW, Fin.prod_univ_two, halfUnit]; cases η 0 <;> cases η 1 <;> norm_num
private lemma fin2_coord1_var_dir :
    boolProdVar halfUnit (fun η : Fin 2 → Bool ↦ if η 1 then (1 : ℝ) else 0) = 1 / 4 ∧
    east1DDirichlet halfUnit 2 (fun η : Fin 2 → Bool ↦ if η 1 then (1 : ℝ) else 0) = 1 / 8 := by
  set f : (Fin 2 → Bool) → ℝ := fun η ↦ if η 1 then 1 else 0; refine ⟨?_, ?_⟩
  · rw [boolProdVar_eq_integral_sq_sub_sq]; simp_rw [integral_eq_sum_bernW, bernW_halfUnit_fin2]
    rw [sum_fin2_bool, sum_fin2_bool]; norm_num [f]
  · rw [east1DDirichlet_def, eastTreeDirichlet_def, Fin.sum_univ_two,
      int_zero fun η ↦ by
        simp [boolSiteVar_def, f, setCoord_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)],
      zero_add, integral_eq_sum_bernW]
    simp_rw [bernW_halfUnit_fin2, show ∀ η : Fin 2 → Bool, eastTreeFac (east1DParent 2) 1 η *
        boolSiteVar halfUnit 1 f η = if η 0 = false then (1 / 4 : ℝ) else 0 from fun η ↦ by
      have hbv : boolSiteVar halfUnit 1 f η = 1 / 4 := by
        simp [boolSiteVar_def, halfUnit, f]; norm_num
      cases hη : η 0
      · rw [eastTreeFac_some_false (rfl : east1DParent 2 1 = some 0) hη, hbv]; norm_num
      · rw [eastTreeFac_some_true (rfl : east1DParent 2 1 = some 0) hη]; simp]
    rw [sum_fin2_bool]; norm_num
/-- Positive and sharpness witness on `Fin 2` at $p = 1/2$: for $f(\eta) = \mathbf{1}_{\eta_1 = 1}$,
$\mathrm{Var}_{1/2}(f) = 1/4 > 0$, $\mathcal{D}_{2, 1/2}(f) = 1/8 > 0$,
`eastInfiniteGap (1/2) ≤ 1/2`, while the constant `0` has variance `0`. -/
theorem exists_nontrivial_east1D_witness :
    ∃ (p : unitInterval) (f : (Fin 2 → Bool) → ℝ),
      (p : ℝ) < 1 ∧ 0 < eastInfiniteGap p ∧ eastInfiniteGap p ≤ 1 / 2 ∧
      0 < boolProdVar p f ∧ 0 < east1DDirichlet p 2 f ∧
      boolProdVar p (fun _ : Fin 2 → Bool ↦ (0 : ℝ)) = 0 := by
  have hp1 : (halfUnit : ℝ) < 1 := by norm_num [halfUnit]
  obtain ⟨hv, hd⟩ := fin2_coord1_var_dir
  have h := eastInfiniteGap_mul_boolProdVar_le halfUnit 2 (fun η ↦ if η 1 then (1 : ℝ) else 0)
  rw [hv, hd] at h
  exact ⟨halfUnit, fun η ↦ if η 1 then 1 else 0, hp1, eastInfiniteGap_pos halfUnit hp1,
    by linarith, by rw [hv]; norm_num, by rw [hd]; norm_num, boolProdVar_const halfUnit 0⟩
/-- Negative sharpness witness: on `Fin 2` at $p = 1/2$, `HasEast1DPoincare` holds for
`(eastInfiniteGap p)⁻¹` but fails for `C = 1`. -/
theorem exists_nontrivial_hasEast1DPoincare_sharpness :
    ∃ p : unitInterval, HasEast1DPoincare p 2 (eastInfiniteGap p)⁻¹ ∧
      ¬ HasEast1DPoincare p 2 1 := by
  refine ⟨halfUnit, hasEast1DPoincare_inv_eastInfiniteGap halfUnit (by norm_num [halfUnit]) 2, ?_⟩
  rw [hasEast1DPoincare_iff]; push Not; obtain ⟨hv, hd⟩ := fin2_coord1_var_dir
  exact ⟨fun η ↦ if η 1 then 1 else 0, by rw [hv, hd]; norm_num⟩
/-- Sharpness witness for the `WellFounded` hypothesis on `Fin 2`: a 2-cycle parent map has zero
Dirichlet form on `η 0 && η 1` while its variance is `3 / 16 > 0`, so no Poincaré constant
exists. -/
theorem exists_cycle_not_hasEastTreePoincare :
    ∃ (p : unitInterval) (par : Fin 2 → Option (Fin 2)),
      (p : ℝ) < 1 ∧ ¬ WellFounded (fun u v : Fin 2 ↦ par v = some u) ∧
      ∀ C : ℝ, ¬ HasEastTreePoincare par p C := by
  let par : Fin 2 → Option (Fin 2) := fun i ↦ if i = 0 then some 1 else some 0
  refine ⟨halfUnit, par, by norm_num [halfUnit], fun hwf ↦ hwf.transGen.irrefl.irrefl 0
    (Relation.TransGen.head (by decide : par 1 = some 0)
      (Relation.TransGen.single (by decide : par 0 = some 1))), fun C hC ↦ ?_⟩
  let f : (Fin 2 → Bool) → ℝ := fun η ↦ if η 0 && η 1 then 1 else 0
  have hf_var : boolProdVar halfUnit f = 3 / 16 := by
    rw [boolProdVar_eq_integral_sq_sub_sq]; simp_rw [integral_eq_sum_bernW, bernW_halfUnit_fin2]
    rw [sum_fin2_bool, sum_fin2_bool]; norm_num [f]
  have hf_dir : eastTreeDirichlet par halfUnit f = 0 := by
    have hz : ∀ (i j : Fin 2), i ≠ j → par i = some j →
        ∫ η, eastTreeFac par i η * boolSiteVar halfUnit i f η ∂μB _ halfUnit = 0 :=
      fun i j hij hp ↦ int_zero fun η ↦ by
        cases hη : η j
        · simp [boolSiteVar_def, show f (setCoord η i true) = f (setCoord η i false) by
            fin_cases i <;> fin_cases j <;> simp_all [f, setCoord_of_ne]]
        · simp [eastTreeFac_some_true hp hη]
    rw [eastTreeDirichlet_def, Fin.sum_univ_two, hz 0 1 (by decide) (by decide),
      hz 1 0 (by decide) (by decide), add_zero]
  have hineq := hC f; rw [hf_var, hf_dir, mul_zero] at hineq; norm_num at hineq
end ProbabilityTheory
