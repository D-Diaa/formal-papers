module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Bruhat Constant-Term Unfolding, Adelic Parabolic Cuspidality, and Self-Associate Reduction

First part of the constant-term pillar in the Langlands–Shahidi method (Langlands 1976 and
Shahidi 1981, §3), formalized from standard Lean axioms:

- Orbital Bruhat-cell constant-term integrals `bruhatCellConstantTerm` and
  `bruhatGroupCellConstantTerm` on product measure spaces $\mu_{U'} \times \mu_Q$, linearity, and
  Fubini cuspidal fiber vanishing (`bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber`).
- Linearity (`parabolicConstantTerm_add`, `parabolicConstantTerm_smul`,
  `parabolicConstantTerm_finset_sum`) and parabolic cuspidality (`IsParabolicCuspidal`) for
  `AutomorphicForm.parabolicConstantTerm` on $\mathrm{GL}_n(\mathbb{A}_F)$, concrete Lebesgue
  and non-zero adelic $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ cuspidal witnesses, non-cuspidal
  sharpness, and Langlands's self-associate two-term constant-term reduction
  `bruhatConstantTermSum = fs + mw₀fs` when intermediate Bruhat cells $w \notin \{e, w_0\}$
  vanish by cuspidality.

## Main declarations

- `bruhatCellConstantTerm`, `bruhatGroupCellConstantTerm`,
  `bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber`,
  `bruhatGroupCellConstantTerm_eq_zero_of_cuspidal_fiber`.
- `bruhatConstantTermSum`, `bruhatConstantTermSum_eq_two_term_of_intermediate_zero`,
  `bruhatConstantTermSum_measure_eq_two_term`.
- `IsParabolicCuspidal`, `parabolicConstantTerm_add`, `parabolicConstantTerm_smul`,
  `parabolicConstantTerm_finset_sum`, `parabolicConstantTerm_finset_sum_eq_two_term`.
- `bruhatCellConstantTerm_fourierMode_eq_zero`, `bruhatCellConstantTerm_centeredLinear_eq_zero`,
  `not_forall_bruhatCellConstantTerm_eq_zero_without_cuspidal`,
  `isParabolicCuspidal_adelicOscillatingCuspWitness`, `not_isParabolicCuspidal_const_one`,
  `exists_isParabolicCuspidal_witness`.
-/

@[expose] public section

namespace AutomorphicForm.LanglandsShahidi.ConstantTerm

open Filter MeasureTheory NumberField Complex

section BruhatConstantTerm

/-- Orbital Bruhat-cell constant-term integral
$\int_{U' \times Q} \Phi(\alpha(u', q))\, \mathrm{d}(\mu_{U'} \times \mu_Q)(u', q)$. -/
noncomputable def bruhatCellConstantTerm {U' Q X : Type*} [MeasurableSpace U'] [MeasurableSpace Q]
    (μU' : Measure U') (μQ : Measure Q) (act : U' → Q → X) (Φ : X → ℂ) : ℂ :=
  ∫ p : U' × Q, Φ (act p.1 p.2) ∂(μU'.prod μQ)

/-- Defining product-integral formula for `bruhatCellConstantTerm`. -/
lemma bruhatCellConstantTerm_def {U' Q X : Type*} [MeasurableSpace U'] [MeasurableSpace Q]
    (μU' : Measure U') (μQ : Measure Q) (act : U' → Q → X) (Φ : X → ℂ) :
    bruhatCellConstantTerm μU' μQ act Φ = ∫ p : U' × Q, Φ (act p.1 p.2) ∂(μU'.prod μQ) := rfl

/-- The Bruhat-cell constant term of the zero function vanishes identically. -/
@[simp] lemma bruhatCellConstantTerm_zero {U' Q X : Type*} [MeasurableSpace U'] [MeasurableSpace Q]
    (μU' : Measure U') (μQ : Measure Q) (act : U' → Q → X) :
    bruhatCellConstantTerm μU' μQ act 0 = 0 := by simp [bruhatCellConstantTerm]

/-- Additivity of `bruhatCellConstantTerm` on $(\mu_{U'} \times \mu_Q)$-integrable pullbacks. -/
theorem bruhatCellConstantTerm_add {U' Q X : Type*} [MeasurableSpace U'] [MeasurableSpace Q]
    (μU' : Measure U') (μQ : Measure Q) (act : U' → Q → X) {Φ₁ Φ₂ : X → ℂ}
    (h₁ : Integrable (fun p : U' × Q ↦ Φ₁ (act p.1 p.2)) (μU'.prod μQ))
    (h₂ : Integrable (fun p : U' × Q ↦ Φ₂ (act p.1 p.2)) (μU'.prod μQ)) :
    bruhatCellConstantTerm μU' μQ act (Φ₁ + Φ₂) =
      bruhatCellConstantTerm μU' μQ act Φ₁ + bruhatCellConstantTerm μU' μQ act Φ₂ := by
  simpa [bruhatCellConstantTerm, Pi.add_apply] using integral_add h₁ h₂

/-- Complex scalar homogeneity of `bruhatCellConstantTerm`. -/
theorem bruhatCellConstantTerm_smul {U' Q X : Type*} [MeasurableSpace U'] [MeasurableSpace Q]
    (μU' : Measure U') (μQ : Measure Q) (act : U' → Q → X) (c : ℂ) (Φ : X → ℂ) :
    bruhatCellConstantTerm μU' μQ act (c • Φ) = c * bruhatCellConstantTerm μU' μQ act Φ := by
  simpa [bruhatCellConstantTerm, Pi.smul_apply, smul_eq_mul] using
    (integral_const_mul c (fun p : U' × Q ↦ Φ (act p.1 p.2)))

/-- **Intermediate Bruhat-cell cuspidal vanishing**: if $\mu_{U'}$ and $\mu_Q$ are $s$-finite,
$(u', q) \mapsto \Phi(\alpha(u', q))$ is $(\mu_{U'} \times \mu_Q)$-integrable, and every inner
$U'$-fiber integral vanishes by cuspidality, then the entire Bruhat-cell integral vanishes. -/
theorem bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber {U' Q X : Type*} [MeasurableSpace U']
    [MeasurableSpace Q] (μU' : Measure U') (μQ : Measure Q) [SFinite μU'] [SFinite μQ]
    (act : U' → Q → X) {Φ : X → ℂ}
    (hΦ : Integrable (fun p : U' × Q ↦ Φ (act p.1 p.2)) (μU'.prod μQ))
    (hcusp : ∀ q : Q, ∫ u' : U', Φ (act u' q) ∂μU' = 0) :
    bruhatCellConstantTerm μU' μQ act Φ = 0 := by
  rw [bruhatCellConstantTerm_def, integral_prod_symm _ hΦ]
  exact integral_eq_zero_of_ae (Eventually.of_forall hcusp)

/-- Group Bruhat-cell orbital integral
$\int_{U' \times Q} \Phi(\iota_{U'}(u')\, w\, \iota_Q(q))\, \mathrm{d}(\mu_{U'} \times \mu_Q)$. -/
noncomputable def bruhatGroupCellConstantTerm {G U' Q : Type*} [Group G] [MeasurableSpace U']
    [MeasurableSpace Q] (μU' : Measure U') (μQ : Measure Q) (ιU' : U' → G) (ιQ : Q → G) (w : G)
    (Φ : G → ℂ) : ℂ :=
  bruhatCellConstantTerm μU' μQ (fun u' q ↦ ιU' u' * w * ιQ q) Φ

/-- Defining formula for `bruhatGroupCellConstantTerm`. -/
lemma bruhatGroupCellConstantTerm_def {G U' Q : Type*} [Group G] [MeasurableSpace U']
    [MeasurableSpace Q] (μU' : Measure U') (μQ : Measure Q) (ιU' : U' → G) (ιQ : Q → G) (w : G)
    (Φ : G → ℂ) :
    bruhatGroupCellConstantTerm μU' μQ ιU' ιQ w Φ =
      ∫ p : U' × Q, Φ (ιU' p.1 * w * ιQ p.2) ∂(μU'.prod μQ) := rfl

/-- Group Bruhat-cell vanishing when every unipotent fiber integral vanishes. -/
theorem bruhatGroupCellConstantTerm_eq_zero_of_cuspidal_fiber {G U' Q : Type*} [Group G]
    [MeasurableSpace U'] [MeasurableSpace Q] (μU' : Measure U') (μQ : Measure Q) [SFinite μU']
    [SFinite μQ] (ιU' : U' → G) (ιQ : Q → G) (w : G) {Φ : G → ℂ}
    (hΦ : Integrable (fun p : U' × Q ↦ Φ (ιU' p.1 * w * ιQ p.2)) (μU'.prod μQ))
    (hcusp : ∀ q : Q, ∫ u' : U', Φ (ιU' u' * w * ιQ q) ∂μU' = 0) :
    bruhatGroupCellConstantTerm μU' μQ ιU' ιQ w Φ = 0 :=
  bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber μU' μQ (fun u' q ↦ ιU' u' * w * ιQ q) hΦ hcusp

/-- Finite Weyl double-coset constant-term sum $\sum_{w \in S} c(w)$. -/
def bruhatConstantTermSum {W V : Type*} [AddCommMonoid V] (S : Finset W) (cellTerm : W → V) : V :=
  ∑ w ∈ S, cellTerm w

/-- Defining finite-sum formula for `bruhatConstantTermSum`. -/
lemma bruhatConstantTermSum_def {W V : Type*} [AddCommMonoid V] (S : Finset W)
    (cellTerm : W → V) : bruhatConstantTermSum S cellTerm = ∑ w ∈ S, cellTerm w := rfl

/-- The Bruhat constant-term sum of the zero family vanishes. -/
@[simp] lemma bruhatConstantTermSum_zero {W V : Type*} [AddCommMonoid V] (S : Finset W) :
    bruhatConstantTermSum S (0 : W → V) = 0 := by simp [bruhatConstantTermSum]

/-- **Langlands self-associate two-term constant-term reduction**: if $e, w_0 \in S$ are distinct
Weyl representatives with contributions $f_s$ and $M_{w_0, s} f_s$, and every intermediate cell
$w \in S \setminus \{e, w_0\}$ vanishes, then $\sum_{w \in S} c(w) = f_s + M_{w_0, s} f_s$. -/
theorem bruhatConstantTermSum_eq_two_term_of_intermediate_zero {W V : Type*}
    [AddCommMonoid V] {S : Finset W} {e w₀ : W} {cellTerm : W → V} {fs mw₀fs : V}
    (he : e ∈ S) (hw₀ : w₀ ∈ S) (hne : e ≠ w₀) (he_val : cellTerm e = fs)
    (hw₀_val : cellTerm w₀ = mw₀fs)
    (hinter : ∀ w ∈ S, w ≠ e → w ≠ w₀ → cellTerm w = 0) :
    bruhatConstantTermSum S cellTerm = fs + mw₀fs := by
  classical
  have hsub : ({e, w₀} : Finset W) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact he
    · exact hw₀
  rw [bruhatConstantTermSum_def, ← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, he_val, hw₀_val]
  · intro w hw hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hinter w hw hnot.1 hnot.2

/-- Combined Fubini + Weyl reduction: if every intermediate Bruhat cell
$w \in S \setminus \{e, w_0\}$ is given by an $s$-finite orbital integral with cuspidal
$U'_w$-fibers, the full Bruhat constant term collapses to $f_s + M_{w_0, s} f_s$. -/
theorem bruhatConstantTermSum_measure_eq_two_term {W : Type*}
    {U' Q X : W → Type*} [∀ w, MeasurableSpace (U' w)] [∀ w, MeasurableSpace (Q w)]
    (μU' : ∀ w, Measure (U' w)) (μQ : ∀ w, Measure (Q w))
    [∀ w, SFinite (μU' w)] [∀ w, SFinite (μQ w)]
    (act : ∀ w, U' w → Q w → X w) (Φ : ∀ w, X w → ℂ)
    {S : Finset W} {e w₀ : W} {cellTerm : W → ℂ} {fs mw₀fs : ℂ}
    (he : e ∈ S) (hw₀ : w₀ ∈ S) (hne : e ≠ w₀)
    (he_val : cellTerm e = fs) (hw₀_val : cellTerm w₀ = mw₀fs)
    (hcell : ∀ w ∈ S, w ≠ e → w ≠ w₀ →
      cellTerm w = bruhatCellConstantTerm (μU' w) (μQ w) (act w) (Φ w))
    (hint : ∀ w ∈ S, w ≠ e → w ≠ w₀ →
      Integrable (fun p : U' w × Q w ↦ Φ w (act w p.1 p.2)) ((μU' w).prod (μQ w)))
    (hcusp : ∀ w ∈ S, w ≠ e → w ≠ w₀ →
      ∀ q : Q w, ∫ u' : U' w, Φ w (act w u' q) ∂(μU' w) = 0) :
    bruhatConstantTermSum S cellTerm = fs + mw₀fs := by
  refine bruhatConstantTermSum_eq_two_term_of_intermediate_zero he hw₀ hne he_val hw₀_val ?_
  intro w hw hwe hww₀
  rw [hcell w hw hwe hww₀]
  exact bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber (μU' w) (μQ w) (act w)
    (hint w hw hwe hww₀) (hcusp w hw hwe hww₀)

end BruhatConstantTerm

section AdelicParabolicCuspidal

variable (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] {n : ℕ} (P : ParabolicBlockPartition n)

variable {R F P} in
/-- Evaluation of `AutomorphicForm.parabolicConstantTermIntegrand` on a coset representative under
left invariance by the rational unipotent radical $N_P(F)$ alone. -/
lemma parabolicConstantTermIntegrand_mk_of_unipotent_invariant
    {f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f (rationalGLHom R F n u₀ * x) = f x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F))
    (u : blockUnipotentSubgroup P (AdeleRing R F)) :
    parabolicConstantTermIntegrand R F P f g (Quotient.mk _ u) = f (u.1 * g) := by
  refine leftCosetEval_mk (fun h hh v ↦ ?_) u
  rcases (mem_rationalUnipotentSubgroup_iff (P := P)).mp hh with ⟨u₀, hu₀, hu₀_eq⟩
  calc
    f ((h * v).1 * g) = f (h.1 * (v.1 * g)) := by rw [Subgroup.coe_mul, mul_assoc]
    _ = f (rationalGLHom R F n u₀ * (v.1 * g)) := by rw [← hu₀_eq]
    _ = f (v.1 * g) := hf u₀ hu₀ (v.1 * g)

variable {R F P} in
/-- Additivity of `AutomorphicForm.parabolicConstantTermIntegrand` for left $N_P(F)$-invariant
functions. -/
theorem parabolicConstantTermIntegrand_add
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf₁ : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f₁ (rationalGLHom R F n u₀ * x) = f₁ x)
    (hf₂ : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f₂ (rationalGLHom R F n u₀ * x) = f₂ x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F)) :
    parabolicConstantTermIntegrand R F P (f₁ + f₂) g =
      parabolicConstantTermIntegrand R F P f₁ g + parabolicConstantTermIntegrand R F P f₂ g := by
  have hf₁₂ : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x,
      (f₁ + f₂) (rationalGLHom R F n u₀ * x) = (f₁ + f₂) x := fun u₀ hu₀ x ↦ by
    simp [Pi.add_apply, hf₁ u₀ hu₀ x, hf₂ u₀ hu₀ x]
  ext z
  refine Quotient.inductionOn z fun u ↦ ?_
  simp [Pi.add_apply, parabolicConstantTermIntegrand_mk_of_unipotent_invariant hf₁,
    parabolicConstantTermIntegrand_mk_of_unipotent_invariant hf₂,
    parabolicConstantTermIntegrand_mk_of_unipotent_invariant hf₁₂]

variable {R F P} in
/-- Scalar homogeneity of `AutomorphicForm.parabolicConstantTermIntegrand` for left
$N_P(F)$-invariant functions. -/
theorem parabolicConstantTermIntegrand_smul (c : ℂ)
    {f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f (rationalGLHom R F n u₀ * x) = f x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F)) :
    parabolicConstantTermIntegrand R F P (c • f) g =
      c • parabolicConstantTermIntegrand R F P f g := by
  have hcf : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x,
      (c • f) (rationalGLHom R F n u₀ * x) = (c • f) x := fun u₀ hu₀ x ↦ by
    simp [Pi.smul_apply, hf u₀ hu₀ x]
  ext z
  refine Quotient.inductionOn z fun u ↦ ?_
  simp [Pi.smul_apply, parabolicConstantTermIntegrand_mk_of_unipotent_invariant hf,
    parabolicConstantTermIntegrand_mk_of_unipotent_invariant hcf]

/-- Additivity of `AutomorphicForm.parabolicConstantTerm` on $\mu_N$-integrable left
$N_P(F)$-invariant functions. -/
theorem parabolicConstantTerm_add
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf₁ : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f₁ (rationalGLHom R F n u₀ * x) = f₁ x)
    (hf₂ : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f₂ (rationalGLHom R F n u₀ * x) = f₂ x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F))
    (hint₁ : Integrable (parabolicConstantTermIntegrand R F P f₁ g) μN)
    (hint₂ : Integrable (parabolicConstantTermIntegrand R F P f₂ g) μN) :
    parabolicConstantTerm R F P μN (f₁ + f₂) g =
      parabolicConstantTerm R F P μN f₁ g + parabolicConstantTerm R F P μN f₂ g := by
  rw [parabolicConstantTerm_def, parabolicConstantTermIntegrand_add hf₁ hf₂ g]
  exact integral_add hint₁ hint₂

/-- Scalar linearity of `AutomorphicForm.parabolicConstantTerm` on left $N_P(F)$-invariant
functions. -/
theorem parabolicConstantTerm_smul
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P))) (c : ℂ)
    {f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f (rationalGLHom R F n u₀ * x) = f x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F)) :
    parabolicConstantTerm R F P μN (c • f) g = c • parabolicConstantTerm R F P μN f g := by
  rw [parabolicConstantTerm_def, parabolicConstantTermIntegrand_smul c hf g]
  exact integral_smul c (parabolicConstantTermIntegrand R F P f g)

private lemma integrable_finset_sum_measure {W α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset W) (F : W → α → ℂ) (h : ∀ w ∈ S, Integrable (F w) μ) :
    Integrable (∑ w ∈ S, F w) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert w₀ T hw₀ ih =>
    rw [Finset.sum_insert hw₀]
    exact (h w₀ (Finset.mem_insert_self w₀ T)).add
      (ih fun w hw ↦ h w (Finset.mem_insert_of_mem hw))

/-- Finite-sum linearity of `AutomorphicForm.parabolicConstantTerm` over any `Finset W`. -/
theorem parabolicConstantTerm_finset_sum {W : Type*}
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (S : Finset W) (fw : W → Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ)
    (hinv : ∀ w ∈ S, ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x,
      fw w (rationalGLHom R F n u₀ * x) = fw w x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F))
    (hint : ∀ w ∈ S, Integrable (parabolicConstantTermIntegrand R F P (fw w) g) μN) :
    parabolicConstantTerm R F P μN (∑ w ∈ S, fw w) g =
      ∑ w ∈ S, parabolicConstantTerm R F P μN (fw w) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert w₀ T hw₀ ih =>
    have hsum_inv : ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x,
        (∑ w ∈ T, fw w) (rationalGLHom R F n u₀ * x) = (∑ w ∈ T, fw w) x := fun u₀ hu₀ x ↦ by
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun w hw ↦ hinv w (Finset.mem_insert_of_mem hw) u₀ hu₀ x
    have hsum_ig : parabolicConstantTermIntegrand R F P (∑ w ∈ T, fw w) g =
        ∑ w ∈ T, parabolicConstantTermIntegrand R F P (fw w) g := by
      ext z
      refine Quotient.inductionOn z fun u ↦ ?_
      rw [parabolicConstantTermIntegrand_mk_of_unipotent_invariant hsum_inv]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun w hw ↦
        (parabolicConstantTermIntegrand_mk_of_unipotent_invariant
          (hinv w (Finset.mem_insert_of_mem hw)) g u).symm
    have hsum_int : Integrable (parabolicConstantTermIntegrand R F P (∑ w ∈ T, fw w) g) μN := by
      rw [hsum_ig]
      exact integrable_finset_sum_measure μN T _ fun w hw ↦ hint w (Finset.mem_insert_of_mem hw)
    rw [Finset.sum_insert hw₀, Finset.sum_insert hw₀]
    rw [parabolicConstantTerm_add R F P μN (hinv w₀ (Finset.mem_insert_self w₀ T)) hsum_inv g
      (hint w₀ (Finset.mem_insert_self w₀ T)) hsum_int]
    rw [ih (fun w hw ↦ hinv w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hint w (Finset.mem_insert_of_mem hw))]

/-- Parabolic cuspidality predicate for $f : \mathrm{GL}_n(\mathbb{A}_F) \to \mathbb{C}$ along a
parabolic block partition $P$ and unipotent quotient measure $\mu_N$. -/
def IsParabolicCuspidal
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ) : Prop :=
  (∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f (rationalGLHom R F n u₀ * x) = f x) ∧
    ∀ g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F),
      parabolicConstantTerm R F P μN f g = 0

/-- Defining equality for `IsParabolicCuspidal`. -/
lemma isParabolicCuspidal_def
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ) :
    IsParabolicCuspidal R F P μN f =
      ((∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f (rationalGLHom R F n u₀ * x) = f x) ∧
        ∀ g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F),
          parabolicConstantTerm R F P μN f g = 0) := rfl

/-- Logical characterization of `IsParabolicCuspidal`. -/
@[simp] lemma isParabolicCuspidal_iff
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ) :
    IsParabolicCuspidal R F P μN f ↔
      (∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x, f (rationalGLHom R F n u₀ * x) = f x) ∧
        ∀ g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F),
          parabolicConstantTerm R F P μN f g = 0 := Iff.rfl

/-- The zero function is unconditionally $(P, \mu_N)$-parabolically cuspidal. -/
theorem isParabolicCuspidal_zero
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P))) :
    IsParabolicCuspidal R F P μN 0 :=
  ⟨fun _ _ _ ↦ rfl, parabolicConstantTerm_zero R F P μN⟩

/-- Every $(P, \mu_N)$-parabolically cuspidal form has vanishing parabolic constant term. -/
theorem parabolicConstantTerm_eq_zero_of_isParabolicCuspidal
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    {μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P))}
    {f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf : IsParabolicCuspidal R F P μN f)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F)) :
    parabolicConstantTerm R F P μN f g = 0 := hf.2 g

/-- Scalar multiples of $(P, \mu_N)$-parabolically cuspidal forms remain parabolically cuspidal. -/
theorem isParabolicCuspidal_smul
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    {μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P))} (c : ℂ)
    {f : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf : IsParabolicCuspidal R F P μN f) :
    IsParabolicCuspidal R F P μN (c • f) := by
  refine ⟨fun u₀ hu₀ x ↦ by simp [Pi.smul_apply, hf.1 u₀ hu₀ x], fun g ↦ ?_⟩
  rw [parabolicConstantTerm_smul R F P μN c hf.1 g, hf.2 g, smul_zero]

/-- Sums of two $(P, \mu_N)$-parabolically cuspidal forms with $\mu_N$-integrable quotient
integrands remain parabolically cuspidal. -/
theorem isParabolicCuspidal_add
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    {μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P))}
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ}
    (hf₁ : IsParabolicCuspidal R F P μN f₁) (hf₂ : IsParabolicCuspidal R F P μN f₂)
    (hint₁ : ∀ g, Integrable (parabolicConstantTermIntegrand R F P f₁ g) μN)
    (hint₂ : ∀ g, Integrable (parabolicConstantTermIntegrand R F P f₂ g) μN) :
    IsParabolicCuspidal R F P μN (f₁ + f₂) := by
  refine ⟨fun u₀ hu₀ x ↦ by simp [Pi.add_apply, hf₁.1 u₀ hu₀ x, hf₂.1 u₀ hu₀ x], fun g ↦ ?_⟩
  rw [parabolicConstantTerm_add R F P μN hf₁.1 hf₂.1 g (hint₁ g) (hint₂ g), hf₁.2 g, hf₂.2 g,
    add_zero]

/-- **Adelic parabolic constant-term two-term reduction**: for a finite family $\{F_w\}_{w \in S}$
of left $N_P(F)$-invariant adelic functions whose intermediate summands $w \notin \{e, w_0\}$ are
$(P, \mu_N)$-parabolically cuspidal, $(\sum_{w \in S} F_w)_P(g) = (F_e)_P(g) + (F_{w_0})_P(g)$. -/
theorem parabolicConstantTerm_finset_sum_eq_two_term {W : Type*}
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    {S : Finset W} {e w₀ : W}
    (fw : W → Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F) → ℂ)
    (he : e ∈ S) (hw₀ : w₀ ∈ S) (hne : e ≠ w₀)
    (hinv : ∀ w ∈ S, ∀ u₀ ∈ blockUnipotentSubgroup P F, ∀ x,
      fw w (rationalGLHom R F n u₀ * x) = fw w x)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing R F))
    (hint : ∀ w ∈ S, Integrable (parabolicConstantTermIntegrand R F P (fw w) g) μN)
    (hcusp : ∀ w ∈ S, w ≠ e → w ≠ w₀ → IsParabolicCuspidal R F P μN (fw w)) :
    parabolicConstantTerm R F P μN (∑ w ∈ S, fw w) g =
      parabolicConstantTerm R F P μN (fw e) g + parabolicConstantTerm R F P μN (fw w₀) g := by
  rw [parabolicConstantTerm_finset_sum R F P μN S fw hinv g hint]
  exact bruhatConstantTermSum_eq_two_term_of_intermediate_zero he hw₀ hne rfl rfl
    fun w hw hwe hww₀ ↦ (hcusp w hw hwe hww₀).2 g

end AdelicParabolicCuspidal

section CuspidalWitnesses

/-- Restricted Lebesgue measure $\lambda_{[0, 1]}$ on the compact real interval $[0, 1]$. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure, Real.volume_Icc]⟩

/-- Concrete orbital vanishing for $\Phi(u', q) = e^{2\pi i u'} e^{-q}$ on $[0, 1] \times [0, 1]$.
-/
theorem bruhatCellConstantTerm_fourierMode_eq_zero :
    bruhatCellConstantTerm unitIntervalMeasure unitIntervalMeasure Prod.mk
      (fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) * Complex.exp (-(p.2 : ℂ))) = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) * Complex.exp (-(p.2 : ℂ))) := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) * Complex.exp (-(p.2 : ℂ)))
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    rw [unitIntervalMeasure, Measure.prod_restrict]
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber
    unitIntervalMeasure unitIntervalMeasure Prod.mk hint fun q ↦ ?_
  rw [unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  dsimp only
  rw [intervalIntegral.integral_mul_const]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) /
        (2 * Real.pi * Complex.I))
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) x := fun x _ ↦ by
    have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I) * (t : ℂ))
        (2 * Real.pi * Complex.I) x := by
      simpa [mul_one] using (hasDerivAt_id x).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp.div_const (2 * Real.pi * Complex.I))
  have hint_iv : IntervalIntegrable
      (fun u' : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (u' : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous (fun u' : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (u' : ℂ)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  simp

/-- Concrete orbital vanishing for $\Phi(u', q) = (u' - 1/2)\, q$ on $[0, 1] \times [0, 1]$. -/
theorem bruhatCellConstantTerm_centeredLinear_eq_zero :
    bruhatCellConstantTerm unitIntervalMeasure unitIntervalMeasure Prod.mk
      (fun p : ℝ × ℝ ↦ ((p.1 - 1 / 2 : ℝ) : ℂ) * (p.2 : ℂ)) = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ((p.1 - 1 / 2 : ℝ) : ℂ) * (p.2 : ℂ)) := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ ↦ ((p.1 - 1 / 2 : ℝ) : ℂ) * (p.2 : ℂ))
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    rw [unitIntervalMeasure, Measure.prod_restrict]
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine bruhatCellConstantTerm_eq_zero_of_cuspidal_fiber
    unitIntervalMeasure unitIntervalMeasure Prod.mk hint fun q ↦ ?_
  rw [unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  dsimp only
  rw [intervalIntegral.integral_mul_const]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (((t ^ 2 / 2 - t / 2 : ℝ) : ℂ)))
        (((x - 1 / 2 : ℝ) : ℂ)) x := fun x _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
    have hlin : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).div_const (2 : ℝ))
    exact (hsq.sub hlin).ofReal_comp
  have hint_iv : IntervalIntegrable (fun u' : ℝ ↦ ((u' - 1 / 2 : ℝ) : ℂ)) volume 0 1 :=
    (by fun_prop : Continuous (fun u' : ℝ ↦ ((u' - 1 / 2 : ℝ) : ℂ))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  norm_num

/-- Non-cuspidal constant-one integral evaluation on $[0, 1] \times [0, 1]$. -/
theorem bruhatCellConstantTerm_const_one_eq_one :
    bruhatCellConstantTerm unitIntervalMeasure unitIntervalMeasure Prod.mk (fun _ ↦ (1 : ℂ)) =
      1 := by
  have huniv : unitIntervalMeasure Set.univ = 1 := by simp [unitIntervalMeasure, Real.volume_Icc]
  rw [bruhatCellConstantTerm_def, integral_const, Measure.real_def, ← Set.univ_prod_univ,
    Measure.prod_prod, huniv]
  simp

/-- **Sharpness of cuspidal fiber vanishing**: without fiber cuspidality, integrable pullbacks on
$s$-finite product spaces need not have zero Bruhat-cell constant term. -/
theorem not_forall_bruhatCellConstantTerm_eq_zero_without_cuspidal :
    ¬ (∀ Φ : ℝ × ℝ → ℂ,
      Integrable Φ (unitIntervalMeasure.prod unitIntervalMeasure) →
        bruhatCellConstantTerm unitIntervalMeasure unitIntervalMeasure Prod.mk Φ = 0) := by
  intro hall
  have hzero := hall (fun _ ↦ (1 : ℂ)) (integrable_const (1 : ℂ))
  rw [bruhatCellConstantTerm_const_one_eq_one] at hzero
  exact one_ne_zero hzero

/-- Upper $2 \times 2$ unitriangular matrix $\begin{psmallmatrix} 1 & x \\ 0 & 1 \end{psmallmatrix}$
in $\mathrm{GL}_2(A)$. -/
def upperUnitriangularGL2 {A : Type*} [CommRing A] (x : A) :
    Matrix.GeneralLinearGroup (Fin 2) A where
  val := Matrix.of ![![1, x], ![0, 1]]
  inv := Matrix.of ![![1, -x], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]

private lemma mat2_ext {A : Type*} {M N : Matrix (Fin 2) (Fin 2) A}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma borelTwo_val_eq {A : Type*} [CommRing A]
    {u : Matrix.GeneralLinearGroup (Fin 2) A}
    (hu : u ∈ blockUnipotentSubgroup borelBlockPartitionTwo A) :
    u = upperUnitriangularGL2 (u.val 0 1) := by
  rcases (mem_blockUnipotentSubgroup_iff (P := borelBlockPartitionTwo)).mp hu with
    ⟨hdiag, hlow, _, _⟩
  exact Units.ext (mat2_ext (hdiag 0 0 rfl) rfl
    (hlow 1 0 (by decide : borelBlockPartitionTwo.blockOf 0 < borelBlockPartitionTwo.blockOf 1))
    (hdiag 1 1 rfl))

private lemma upperUnitriangularGL2_mul {A : Type*} [CommRing A] (x y : A) :
    upperUnitriangularGL2 x * upperUnitriangularGL2 y = upperUnitriangularGL2 (x + y) :=
  Units.ext (mat2_ext (by simp [upperUnitriangularGL2, Matrix.mul_apply])
    (by simp [upperUnitriangularGL2, Matrix.mul_apply, add_comm])
    (by simp [upperUnitriangularGL2, Matrix.mul_apply])
    (by simp [upperUnitriangularGL2, Matrix.mul_apply]))

private lemma upperUnitriangularGL2_zpow {A : Type*} [CommRing A] (x : A) (m : ℤ) :
    upperUnitriangularGL2 x ^ m = upperUnitriangularGL2 (m • x) := by
  let φ : Multiplicative A →* Matrix.GeneralLinearGroup (Fin 2) A :=
    { toFun := fun a ↦ upperUnitriangularGL2 (Multiplicative.toAdd a)
      map_one' := Units.ext (mat2_ext rfl (by simp [upperUnitriangularGL2]) rfl rfl)
      map_mul' := fun a b ↦ (upperUnitriangularGL2_mul _ _).symm }
  simpa [φ] using (φ.map_zpow (Multiplicative.ofAdd x) m).symm

/-- Infinite-place unipotent shift
$u_\infty = \begin{psmallmatrix} 1 & (1, 0) \\ 0 & 1 \end{psmallmatrix} \in
N_{B_2}(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def adelicInfShift :
    blockUnipotentSubgroup borelBlockPartitionTwo (AdeleRing ℤ ℚ) :=
  ⟨upperUnitriangularGL2 ((1 : InfiniteAdeleRing ℚ), (0 : IsDedekindDomain.FiniteAdeleRing ℤ ℚ)), by
    rw [mem_blockUnipotentSubgroup_iff, borelBlockPartitionTwo_blockOf]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · subst hij
      fin_cases i
      · rfl
      · rfl
    · fin_cases i
      · exact False.elim (not_lt_of_ge (Fin.zero_le j) hij)
      · fin_cases j
        · rfl
        · exact False.elim (lt_irrefl _ hij)
    · subst hij
      fin_cases i
      · rfl
      · rfl
    · fin_cases i
      · exact False.elim (not_lt_of_ge (Fin.zero_le j) hij)
      · fin_cases j
        · rfl
        · exact False.elim (lt_irrefl _ hij)⟩

private lemma borelTwo_mul_comm {A : Type*} [CommRing A]
    {u v : Matrix.GeneralLinearGroup (Fin 2) A}
    (hu : u ∈ blockUnipotentSubgroup borelBlockPartitionTwo A)
    (hv : v ∈ blockUnipotentSubgroup borelBlockPartitionTwo A) :
    u * v = v * u := by
  rw [borelTwo_val_eq hu, borelTwo_val_eq hv, upperUnitriangularGL2_mul, upperUnitriangularGL2_mul,
    add_comm]

private lemma rational_borelTwo_mem_adelic {u₀ : Matrix.GeneralLinearGroup (Fin 2) ℚ}
    (hu₀ : u₀ ∈ blockUnipotentSubgroup borelBlockPartitionTwo ℚ) :
    rationalGLHom ℤ ℚ 2 u₀ ∈ blockUnipotentSubgroup borelBlockPartitionTwo (AdeleRing ℤ ℚ) := by
  rw [borelTwo_val_eq hu₀]
  have hmap : rationalGLHom ℤ ℚ 2 (upperUnitriangularGL2 (u₀.val 0 1)) =
      upperUnitriangularGL2 (algebraMap ℚ (AdeleRing ℤ ℚ) (u₀.val 0 1)) :=
    Units.ext (mat2_ext (by simp [rationalGLHom_val_apply, upperUnitriangularGL2])
      (by simp [rationalGLHom_val_apply, upperUnitriangularGL2])
      (by simp [rationalGLHom_val_apply, upperUnitriangularGL2])
      (by simp [rationalGLHom_val_apply, upperUnitriangularGL2]))
  rw [hmap, mem_blockUnipotentSubgroup_iff, borelBlockPartitionTwo_blockOf]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · subst hij
    fin_cases i
    · rfl
    · rfl
  · fin_cases i
    · exact False.elim (not_lt_of_ge (Fin.zero_le j) hij)
    · fin_cases j
      · rfl
      · exact False.elim (lt_irrefl _ hij)
  · subst hij
    fin_cases i
    · rfl
    · rfl
  · fin_cases i
    · exact False.elim (not_lt_of_ge (Fin.zero_le j) hij)
    · fin_cases j
      · rfl
      · exact False.elim (lt_irrefl _ hij)

private def primeTwoHeightOne : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  ne_bot := by simp

private lemma adelicInfShift_zpow_mem_rational_imp_zero {m : ℤ}
    {u₀ : Matrix.GeneralLinearGroup (Fin 2) ℚ}
    (heq : adelicInfShift.1 ^ m = rationalGLHom ℤ ℚ 2 u₀) : m = 0 := by
  have hval : (adelicInfShift.1 ^ m).val 0 1 = (rationalGLHom ℤ ℚ 2 u₀).val 0 1 := by rw [heq]
  rw [adelicInfShift, upperUnitriangularGL2_zpow] at hval
  change (m • ((1 : InfiniteAdeleRing ℚ), (0 : IsDedekindDomain.FiniteAdeleRing ℤ ℚ))) =
    algebraMap ℚ (AdeleRing ℤ ℚ) (u₀.val 0 1) at hval
  have hsnd : ((0 : IsDedekindDomain.FiniteAdeleRing ℤ ℚ) primeTwoHeightOne) =
      (algebraMap ℚ (AdeleRing ℤ ℚ) (u₀.val 0 1)).2 primeTwoHeightOne := by
    have h2 := congrArg Prod.snd hval
    simpa using congrArg (fun f : IsDedekindDomain.FiniteAdeleRing ℤ ℚ ↦ f primeTwoHeightOne) h2
  rw [AdeleRing.algebraMap_snd_apply] at hsnd
  have hq : u₀.val 0 1 = 0 :=
    (map_eq_zero_iff (algebraMap ℚ (primeTwoHeightOne.adicCompletion ℚ))
      (RingHom.injective _)).mp hsnd.symm
  have hfst : (m • (1 : InfiniteAdeleRing ℚ)) Rat.infinitePlace =
      (algebraMap ℚ (AdeleRing ℤ ℚ) (u₀.val 0 1)).1 Rat.infinitePlace :=
    congrArg (fun f : InfiniteAdeleRing ℚ ↦ f Rat.infinitePlace) (congrArg Prod.fst hval)
  rw [hq, map_zero, Prod.fst_zero, Pi.zero_apply, Pi.smul_apply, Pi.one_apply, zsmul_one] at hfst
  have hmr : (algebraMap ℚ Rat.infinitePlace.Completion) (m : ℚ) = 0 := by simpa using hfst
  have hmq : (m : ℚ) = 0 :=
    (map_eq_zero_iff (algebraMap ℚ Rat.infinitePlace.Completion) (RingHom.injective _)).mp hmr
  exact Int.cast_eq_zero.mp hmq

/-- Abelian unipotent subgroup $K = N_{B_2}(\mathbb{Q}) \cdot \langle u_\infty \rangle \le
\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def adelicOscillatingSubgroup :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ)) where
  carrier := {k | ∃ m : ℤ, ∃ u₀ ∈ blockUnipotentSubgroup borelBlockPartitionTwo ℚ,
    k = rationalGLHom ℤ ℚ 2 u₀ * adelicInfShift.1 ^ m}
  one_mem' := ⟨0, 1, Subgroup.one_mem _, by simp⟩
  mul_mem' := by
    rintro x y ⟨m₁, u₁, hu₁, rfl⟩ ⟨m₂, u₂, hu₂, rfl⟩
    have hcomm := borelTwo_mul_comm (Subgroup.zpow_mem _ adelicInfShift.2 m₁)
      (rational_borelTwo_mem_adelic hu₂)
    refine ⟨m₁ + m₂, u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, ?_⟩
    rw [map_mul, zpow_add, mul_assoc, ← mul_assoc (adelicInfShift.1 ^ m₁), hcomm, mul_assoc,
      mul_assoc]
  inv_mem' := by
    rintro x ⟨m, u₀, hu₀, rfl⟩
    have hcomm := borelTwo_mul_comm (Subgroup.zpow_mem _ adelicInfShift.2 (-m))
      (rational_borelTwo_mem_adelic (Subgroup.inv_mem _ hu₀))
    refine ⟨-m, u₀⁻¹, Subgroup.inv_mem _ hu₀, ?_⟩
    rw [mul_inv_rev, ← zpow_neg, ← map_inv, hcomm]

private lemma decomp_oscillating_unique {m₁ m₂ : ℤ}
    {u₁ u₂ : Matrix.GeneralLinearGroup (Fin 2) ℚ}
    (heq : rationalGLHom ℤ ℚ 2 u₁ * adelicInfShift.1 ^ m₁ =
      rationalGLHom ℤ ℚ 2 u₂ * adelicInfShift.1 ^ m₂) : m₁ = m₂ := by
  have hpow : adelicInfShift.1 ^ (m₁ - m₂) = rationalGLHom ℤ ℚ 2 (u₁⁻¹ * u₂) := by
    rw [zpow_sub, map_mul, map_inv]
    calc
      adelicInfShift.1 ^ m₁ * (adelicInfShift.1 ^ m₂)⁻¹ =
          (rationalGLHom ℤ ℚ 2 u₁)⁻¹ * (rationalGLHom ℤ ℚ 2 u₁ * adelicInfShift.1 ^ m₁) *
            (adelicInfShift.1 ^ m₂)⁻¹ := by group
      _ = (rationalGLHom ℤ ℚ 2 u₁)⁻¹ * (rationalGLHom ℤ ℚ 2 u₂ * adelicInfShift.1 ^ m₂) *
            (adelicInfShift.1 ^ m₂)⁻¹ := by rw [heq]
      _ = (rationalGLHom ℤ ℚ 2 u₁)⁻¹ * rationalGLHom ℤ ℚ 2 u₂ := by group
  exact sub_eq_zero.mp (adelicInfShift_zpow_mem_rational_imp_zero hpow)

/-- Parity character $\chi : K \to \mathbb{C}^\times$ trivial on $N_{B_2}(\mathbb{Q})$ and sending
$u_\infty \mapsto -1$. -/
noncomputable def adelicParityChar : adelicOscillatingSubgroup →* ℂˣ where
  toFun k := (-1 : ℂˣ) ^ Classical.choose k.2
  map_one' := by
    rcases Classical.choose_spec (1 : adelicOscillatingSubgroup).2 with ⟨u₀, _, heq⟩
    have hm : Classical.choose (1 : adelicOscillatingSubgroup).2 = 0 :=
      decomp_oscillating_unique (u₂ := 1) (by simpa using heq.symm)
    rw [hm, zpow_zero]
  map_mul' k₁ k₂ := by
    set n₁ := Classical.choose k₁.2
    set n₂ := Classical.choose k₂.2
    set n₁₂ := Classical.choose (k₁ * k₂).2
    rcases Classical.choose_spec k₁.2 with ⟨u₁, _, hk₁⟩
    rcases Classical.choose_spec k₂.2 with ⟨u₂, hu₂, hk₂⟩
    rcases Classical.choose_spec (k₁ * k₂).2 with ⟨u₃, _, hk₃⟩
    have hcomm := borelTwo_mul_comm (Subgroup.zpow_mem _ adelicInfShift.2 n₁)
      (rational_borelTwo_mem_adelic hu₂)
    have hprod : (k₁ * k₂).1 = rationalGLHom ℤ ℚ 2 (u₁ * u₂) * adelicInfShift.1 ^ (n₁ + n₂) := by
      calc
        (k₁ * k₂).1 = k₁.1 * k₂.1 := rfl
        _ = (rationalGLHom ℤ ℚ 2 u₁ * adelicInfShift.1 ^ n₁) *
              (rationalGLHom ℤ ℚ 2 u₂ * adelicInfShift.1 ^ n₂) := by rw [hk₁, hk₂]
        _ = rationalGLHom ℤ ℚ 2 (u₁ * u₂) * adelicInfShift.1 ^ (n₁ + n₂) := by
          rw [map_mul, zpow_add, mul_assoc, ← mul_assoc (adelicInfShift.1 ^ n₁), hcomm, mul_assoc,
            mul_assoc]
    have hm : n₁₂ = n₁ + n₂ := decomp_oscillating_unique (hk₃.symm.trans hprod)
    rw [hm, zpow_add]

/-- Defining evaluation formula for `adelicParityChar`. -/
lemma adelicParityChar_apply (k : adelicOscillatingSubgroup) :
    adelicParityChar k = (-1 : ℂˣ) ^ Classical.choose k.2 := rfl

/-- Concrete non-zero function $f_{\mathrm{osc}} : \mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}}) \to
\mathbb{C}$ left-invariant under $N_{B_2}(\mathbb{Q})$ and alternating in sign under left
translation by `adelicInfShift`. -/
noncomputable def adelicOscillatingCuspWitness
    (g : Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ)) : ℂ :=
  (adelicParityChar
    ⟨g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel adelicOscillatingSubgroup) g))⁻¹,
      QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq _))⟩ : ℂ)

private lemma adelicOscillatingCuspWitness_mul_left (k : adelicOscillatingSubgroup)
    (g : Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ)) :
    adelicOscillatingCuspWitness (k.1 * g) =
      (adelicParityChar k : ℂ) * adelicOscillatingCuspWitness g := by
  have hq : Quotient.mk (QuotientGroup.rightRel adelicOscillatingSubgroup) (k.1 * g) =
      Quotient.mk (QuotientGroup.rightRel adelicOscillatingSubgroup) g := by
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    have hk : g * (k.1 * g)⁻¹ = k.1⁻¹ := by group
    rw [hk]
    exact Subgroup.inv_mem _ k.2
  have hsub : (⟨k.1 * g *
        (Quotient.out (Quotient.mk (QuotientGroup.rightRel adelicOscillatingSubgroup)
          (k.1 * g)))⁻¹,
        QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq _))⟩ :
      adelicOscillatingSubgroup) =
      k * ⟨g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel adelicOscillatingSubgroup) g))⁻¹,
        QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq _))⟩ := by
    ext
    simp [hq, mul_assoc]
  rw [adelicOscillatingCuspWitness, adelicOscillatingCuspWitness, hsub, map_mul, Units.val_mul]

/-- Explicit non-zero two-point measure $\delta_{[1]} + \delta_{[u_\infty]}$ on the discrete
unipotent quotient $N_{B_2}(\mathbb{Q}) \backslash N_{B_2}(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def adelicTwoPointCosetMeasure :
    @Measure (RightCosetQuotient (rationalUnipotentSubgroup ℤ ℚ borelBlockPartitionTwo)) ⊤ :=
  @Measure.dirac _ ⊤ (Quotient.mk _ 1) + @Measure.dirac _ ⊤ (Quotient.mk _ adelicInfShift)

private lemma integral_two_dirac {α : Type*} [MeasurableSpace α] (a b : α) (F : α → ℂ)
    (hF : Measurable F) :
    ∫ x, F x ∂(Measure.dirac a + Measure.dirac b) = F a + F b := by
  have hsm : StronglyMeasurable F := hF.stronglyMeasurable
  rw [integral_add_measure (integrable_dirac' hsm (by simp)) (integrable_dirac' hsm (by simp))]
  rw [integral_dirac' F a hsm, integral_dirac' F b hsm]

/-- Unconditional concrete producer: `adelicOscillatingCuspWitness` is non-zero and
$(B_2, \mu_{N, 2})$-parabolically cuspidal on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$. -/
theorem isParabolicCuspidal_adelicOscillatingCuspWitness :
    adelicOscillatingCuspWitness 1 ≠ 0 ∧
      @IsParabolicCuspidal ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
        adelicTwoPointCosetMeasure adelicOscillatingCuspWitness := by
  have hinv : ∀ u₀ ∈ blockUnipotentSubgroup borelBlockPartitionTwo ℚ, ∀ x,
      adelicOscillatingCuspWitness (rationalGLHom ℤ ℚ 2 u₀ * x) =
        adelicOscillatingCuspWitness x := by
    intro u₀ hu₀ x
    have hk : rationalGLHom ℤ ℚ 2 u₀ ∈ adelicOscillatingSubgroup := ⟨0, u₀, hu₀, by simp⟩
    rw [adelicOscillatingCuspWitness_mul_left ⟨rationalGLHom ℤ ℚ 2 u₀, hk⟩ x]
    rcases Classical.choose_spec (⟨rationalGLHom ℤ ℚ 2 u₀, hk⟩ : adelicOscillatingSubgroup).2 with
      ⟨u₁, _, heq⟩
    have hm : Classical.choose (⟨rationalGLHom ℤ ℚ 2 u₀, hk⟩ : adelicOscillatingSubgroup).2 = 0 :=
      decomp_oscillating_unique (u₂ := u₀) (by simpa using heq.symm)
    rw [adelicParityChar_apply, hm, zpow_zero, Units.val_one, one_mul]
  refine ⟨?_, hinv, fun g ↦ ?_⟩
  · rw [adelicOscillatingCuspWitness]
    exact Units.ne_zero _
  · rw [@parabolicConstantTerm_def ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
      adelicTwoPointCosetMeasure, adelicTwoPointCosetMeasure]
    rw [@integral_two_dirac _ ⊤ (Quotient.mk _ 1) (Quotient.mk _ adelicInfShift) _
      measurable_from_top]
    rw [parabolicConstantTermIntegrand_mk_of_unipotent_invariant hinv g 1]
    rw [parabolicConstantTermIntegrand_mk_of_unipotent_invariant hinv g adelicInfShift]
    rw [Subgroup.coe_one, one_mul]
    have hshift_mem : adelicInfShift.1 ∈ adelicOscillatingSubgroup :=
      ⟨1, 1, Subgroup.one_mem _, by simp⟩
    rw [adelicOscillatingCuspWitness_mul_left ⟨adelicInfShift.1, hshift_mem⟩ g]
    rcases Classical.choose_spec (⟨adelicInfShift.1, hshift_mem⟩ : adelicOscillatingSubgroup).2 with
      ⟨u₁, _, heq⟩
    have hm : Classical.choose (⟨adelicInfShift.1, hshift_mem⟩ : adelicOscillatingSubgroup).2 =
        1 := decomp_oscillating_unique (u₂ := 1) (by simpa using heq.symm)
    rw [adelicParityChar_apply, hm, zpow_one, Units.val_neg, Units.val_one, neg_one_mul,
      add_neg_cancel]

/-- **Sharpness for `IsParabolicCuspidal`**: the constant-one automorphic function on
$\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ is not $(B_2, \mu_{N, 2})$-parabolically cuspidal. -/
theorem not_isParabolicCuspidal_const_one :
    ¬ @IsParabolicCuspidal ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
      adelicTwoPointCosetMeasure (fun _ ↦ (1 : ℂ)) := by
  intro hcusp
  have h0 := hcusp.2 1
  rw [@parabolicConstantTerm_def ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
    adelicTwoPointCosetMeasure, adelicTwoPointCosetMeasure] at h0
  rw [@integral_two_dirac _ ⊤ (Quotient.mk _ 1) (Quotient.mk _ adelicInfShift) _
    measurable_from_top] at h0
  rw [parabolicConstantTermIntegrand_mk_of_unipotent_invariant (fun _ _ _ ↦ rfl) 1 1] at h0
  rw [parabolicConstantTermIntegrand_mk_of_unipotent_invariant (fun _ _ _ ↦ rfl) 1 adelicInfShift]
    at h0
  norm_num at h0

/-- Joint non-vacuity witness for `IsParabolicCuspidal` on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$
with non-zero measure and non-zero cuspidal function alongside a non-cuspidal witness. -/
theorem exists_isParabolicCuspidal_witness :
    adelicTwoPointCosetMeasure ≠ 0 ∧
      (∃ f : Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ) → ℂ,
        f ≠ 0 ∧
          @IsParabolicCuspidal ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
            adelicTwoPointCosetMeasure f) ∧
      ∃ f : Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ) → ℂ,
        ¬ @IsParabolicCuspidal ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
          adelicTwoPointCosetMeasure f := by
  refine ⟨?_,
    ⟨adelicOscillatingCuspWitness, ?_, isParabolicCuspidal_adelicOscillatingCuspWitness.2⟩,
    ⟨fun _ ↦ 1, not_isParabolicCuspidal_const_one⟩⟩
  · intro hzero
    refine not_isParabolicCuspidal_const_one ⟨fun _ _ _ ↦ rfl, fun g ↦ ?_⟩
    rw [@parabolicConstantTerm_def ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
      adelicTwoPointCosetMeasure, hzero, @integral_zero_measure _ _ _ _ ⊤]
  · intro hzero
    exact isParabolicCuspidal_adelicOscillatingCuspWitness.1 (congrFun hzero 1)

end CuspidalWitnesses

end AutomorphicForm.LanglandsShahidi.ConstantTerm

end
