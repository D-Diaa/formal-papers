module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeTraceExpansion

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Edge Test-Functional Derivatives and Partial-Composition Bounds

Under standard Lean axioms, smoothness, operator-norm bounds on iterated Fréchet derivatives,
continuity of composed
directional derivatives, and `EdgeGreenUpgrade` regularity/Ward/good-set/global bounds for
`edgeProductTest` and `edgeProductTestPartial` composed with `smoothedEdgeCount`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexETD (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Test-Functional Derivatives, Polarization Bounds, and Continuity -/
section EdgeTestDerivatives

/-- Uniform Faà di Bruno constant for `edgeProductTest k` of order `m ≥ 1`. -/
def edgeFdbConst (k m : ℕ) (hm : 1 ≤ m) : ℝ :=
  Classical.choose (exists_faaDiBruno_bound_edgeProductTest k m hm)

theorem edgeFdbConst_nonneg (k m : ℕ) (hm : 1 ≤ m) : 0 ≤ edgeFdbConst k m hm :=
  (Classical.choose_spec (exists_faaDiBruno_bound_edgeProductTest k m hm)).1

/-- Faà di Bruno bound for `edgeProductTest k ∘ f` in terms of `edgeFdbConst`. -/
theorem abs_iteratedDeriv_edgeProductTest_comp_le {k m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → Fin k → ℝ} (hf : ∀ q, ContDiff ℝ (m : ℕ∞) (fun s ↦ f s q))
    (t D : ℝ) (hD : 0 ≤ D)
    (hbd : ∀ q, ∀ i ∈ Finset.Icc 1 m, |iteratedDeriv i (fun s ↦ f s q) t| ≤ D) :
    |iteratedDeriv m (fun u ↦ edgeProductTest k (f u)) t| ≤
      edgeFdbConst k m hm * (D + D ^ m) :=
  (Classical.choose_spec (exists_faaDiBruno_bound_edgeProductTest k m hm)).2 f hf t D hD hbd

/-- Remainder constant for the third derivative of `edgeProductTest k ∘ f` minus its linear
third-derivative term. -/
def edgeD3SubConst (k : ℕ) : ℝ :=
  Classical.choose (exists_bound_iteratedDeriv_three_edgeProductTest_comp_sub k)

theorem edgeD3SubConst_nonneg (k : ℕ) : 0 ≤ edgeD3SubConst k :=
  (Classical.choose_spec (exists_bound_iteratedDeriv_three_edgeProductTest_comp_sub k)).1

/-- Nonlinear third-derivative remainder bound for `edgeProductTest k ∘ f` via `edgeD3SubConst`. -/
theorem abs_iteratedDeriv_three_edgeProductTest_comp_sub_le (k : ℕ)
    {f : ℝ → Fin k → ℝ} (hf : ∀ q, ContDiff ℝ (3 : ℕ∞) (fun s ↦ f s q)) (t : ℝ) :
    |iteratedDeriv 3 (fun u ↦ edgeProductTest k (f u)) t -
      ∑ r : Fin k, edgeProductTestPartial k r (f t) *
        iteratedDeriv 3 (fun u ↦ f u r) t| ≤
      edgeD3SubConst k *
        ((∑ r : Fin k, |deriv (fun u ↦ f u r) t|) ^ 3 +
          (∑ r : Fin k, |deriv (fun u ↦ f u r) t|) *
            (∑ r : Fin k, |iteratedDeriv 2 (fun u ↦ f u r) t|)) :=
  (Classical.choose_spec (exists_bound_iteratedDeriv_three_edgeProductTest_comp_sub k)).2 f hf t

private lemma continuous_sum_finset_etd {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `edgeProductTestPartial k r x` equals the Fréchet derivative of `edgeProductTest k` at `x`
applied to the `r`-th standard basis vector `Pi.single r 1`. -/
theorem edgeProductTestPartial_eq_fderiv (k : ℕ) (r : Fin k) (x : Fin k → ℝ) :
    edgeProductTestPartial k r x = fderiv ℝ (edgeProductTest k) x (Pi.single r 1) := by
  let f : ℝ → Fin k → ℝ := fun u ↦ x + u • Pi.single r 1
  have hf_coord (q : Fin k) :
      HasDerivAt (fun u : ℝ ↦ f u q) ((Pi.single r (1 : ℝ) : Fin k → ℝ) q) 0 := by
    have h1 : (fun u : ℝ ↦ f u q) = fun u ↦ x q + u * (Pi.single r (1 : ℝ) : Fin k → ℝ) q := by
      funext u; simp [f, smul_eq_mul]
    rw [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single r (1 : ℝ) : Fin k → ℝ) q)).const_add
      (x q)
  have hf_line : HasDerivAt f (Pi.single r (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u • (Pi.single r (1 : ℝ) : Fin k → ℝ))
        ((1 : ℝ) • (Pi.single r (1 : ℝ) : Fin k → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ) : Fin k → ℝ)
    simpa [f] using h1.const_add x
  have hcomp : HasDerivAt (fun u : ℝ ↦ edgeProductTest k (f u))
      (fderiv ℝ (edgeProductTest k) x (Pi.single r 1)) 0 := by
    have hF : HasFDerivAt (edgeProductTest k) (fderiv ℝ (edgeProductTest k) x) (f 0) := by
      simpa [f] using ((contDiff_edgeProductTest k).differentiable (by simp) x).hasFDerivAt
    exact hF.comp_hasDerivAt 0 hf_line
  have hd := deriv_edgeProductTest_comp (k := k) (f := f) (t := 0)
    fun q ↦ (hf_coord q).differentiableAt
  rw [hcomp.deriv] at hd
  have hrhs : ∑ q : Fin k, edgeProductTestPartial k q (f 0) * deriv (fun u ↦ f u q) 0 =
      edgeProductTestPartial k r x := by
    rw [Finset.sum_eq_single r]
    · simp only [(hf_coord r).deriv, Pi.single_eq_same, mul_one, f, zero_smul, add_zero]
    · intro q _ hqr
      rw [(hf_coord q).deriv, Pi.single_eq_of_ne hqr, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  linarith

/-- `edgeProductTestPartial k r` is `C^∞` on `Fin k → ℝ`. -/
theorem contDiff_edgeProductTestPartial (k : ℕ) (r : Fin k) :
    ContDiff ℝ (⊤ : ℕ∞) (edgeProductTestPartial k r) := by
  have heq : edgeProductTestPartial k r =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ)))
        (fderiv ℝ (edgeProductTest k) x) :=
    funext fun x ↦ edgeProductTestPartial_eq_fderiv k r x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))).contDiff.comp
    (contDiff_infty_iff_fderiv.mp (contDiff_edgeProductTest k)).2

theorem contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

theorem iteratedDeriv_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv m f t : ℝ) : ℂ) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      conv_lhs => rw [iteratedDeriv_succ]
      conv_rhs => rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ)) =
          fun u ↦ ((iteratedDeriv m f u : ℝ) : ℂ) := funext fun u ↦ ih u
      rw [heq]
      have hd : DifferentiableAt ℝ (iteratedDeriv m f) t :=
        (contDiff_iteratedDeriv_top hf m).differentiable (by simp) t
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

/-- `iteratedDeriv m` along a line `t ↦ x + t • v` equals the diagonal value of
`iteratedFDeriv ℝ m H x`. -/
private lemma iteratedDeriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (x v : E) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ H (x + s • v)) t =
      iteratedFDeriv ℝ m H (x + t • v) (fun _ ↦ v) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      rw [iteratedDeriv_succ, funext ih]
      have hcd_m : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ m H) :=
        hH.iteratedFDeriv_right (by simp)
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have hf1 : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ m H y (fun _ ↦ v))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ (fun _ ↦ v)).comp
            (fderiv ℝ (iteratedFDeriv ℝ m H) (x + t • v))) (x + t • v) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ (fun _ ↦ v)).hasFDerivAt.comp
          (x + t • v) ((hcd_m.differentiable (by simp) _).hasFDerivAt)
      have hcomp_d := hf1.comp_hasDerivAt t hline
      change deriv ((fun y ↦ iteratedFDeriv ℝ m H y (fun _ ↦ v)) ∘ fun s : ℝ ↦ x + s • v) t = _
      rw [hcomp_d.deriv]
      change fderiv ℝ (iteratedFDeriv ℝ m H) (x + t • v) v (fun _ ↦ v) = _
      rw [iteratedFDeriv_succ_apply_left]; rfl

/-- Symmetry of `iteratedFDeriv ℝ m H x` under all permutations of `Fin m` for `C^∞` `H`. -/
private lemma iteratedFDeriv_symmetric_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ∀ (m : ℕ) (x : E) (σ : Equiv.Perm (Fin m)) (v : Fin m → E),
      iteratedFDeriv ℝ m H x (v ∘ σ) = iteratedFDeriv ℝ m H x v := by
  have hadj : ∀ (n : ℕ) (x : E) (i : Fin (n + 1)) (v : Fin (n + 2) → E),
      iteratedFDeriv ℝ (n + 2) H x (v ∘ Equiv.swap i.castSucc i.succ) =
        iteratedFDeriv ℝ (n + 2) H x v := by
    have htwo : ∀ (n : ℕ) (x : E) (v : Fin (n + 2) → E),
        iteratedFDeriv ℝ (n + 2) H x v =
          fderiv ℝ (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n H y (Fin.tail (Fin.tail v)))) x
            (v 0) (v 1) := by
      intro n x v
      let g : E → ℝ := fun y ↦ iteratedFDeriv ℝ n H y (Fin.tail (Fin.tail v))
      have hcd_n : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ n H) := hH.iteratedFDeriv_right (by simp)
      have hcd_n1 : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (n + 1) H) :=
        hH.iteratedFDeriv_right (by simp)
      have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℝ
          (Fin.tail (Fin.tail v))).contDiff.comp hcd_n
      have hinner (y : E) : iteratedFDeriv ℝ (n + 1) H y (Fin.tail v) = fderiv ℝ g y (v 1) := by
        simpa [g, Fin.tail] using
          (hcd_n.differentiable (by simp) y).iteratedFDeriv_succ_apply_left' (m := Fin.tail v)
      rw [(hcd_n1.differentiable (by simp) x).iteratedFDeriv_succ_apply_left' (m := v),
        funext hinner]
      have hfd := ((ContinuousLinearMap.apply ℝ ℝ (v 1)).hasFDerivAt.comp x
        (((contDiff_infty_iff_fderiv.mp hg_cd).2.differentiable (by simp) x).hasFDerivAt)).fderiv
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (v 0)) hfd
    intro n
    induction n with
    | zero =>
        intro x i v
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        have htail_eq :
            Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin 2) 1)) = Fin.tail (Fin.tail v) :=
          funext fun k ↦ Fin.elim0 k
        rw [htwo 0 x, htwo 0 x]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [htail_eq]
        have hcd0 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ iteratedFDeriv ℝ 0 H y (Fin.tail (Fin.tail v))) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) ℝ
            (Fin.tail (Fin.tail v))).contDiff.comp (hH.iteratedFDeriv_right (by simp))
        simpa [Function.comp_def] using
          (hcd0.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (v 1) (v 0)
    | succ n ih =>
        intro x i v
        refine Fin.cases ?_ ?_ i
        · have htail_eq :
              Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (n + 3)) 1)) = Fin.tail (Fin.tail v) := by
            funext k; simp only [Fin.tail, Function.comp_def]
            have hk0 : k.succ.succ ≠ (0 : Fin (n + 3)) := Fin.succ_ne_zero _
            have hk1 : k.succ.succ ≠ (1 : Fin (n + 3)) := fun h ↦
              Fin.succ_ne_zero k (Fin.succ_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
          rw [htwo (n + 1) x, htwo (n + 1) x]
          simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
          rw [htail_eq]
          have hcd1 : ContDiff ℝ (⊤ : ℕ∞)
              (fun y ↦ iteratedFDeriv ℝ (n + 1) H y (Fin.tail (Fin.tail v))) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) ℝ
              (Fin.tail (Fin.tail v))).contDiff.comp (hH.iteratedFDeriv_right (by simp))
          simpa [Function.comp_def] using
            (hcd1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (v 1) (v 0)
        · intro j
          have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (n + 2) H) :=
            hH.iteratedFDeriv_right (by simp)
          have hpt (y : E) :
              iteratedFDeriv ℝ (n + 2) H y (Fin.tail v ∘ Equiv.swap j.castSucc j.succ) =
                iteratedFDeriv ℝ (n + 2) H y (Fin.tail v) := ih y j (Fin.tail v)
          have htail : Fin.tail (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
              Fin.tail v ∘ Equiv.swap j.castSucc j.succ := by
            funext k; simp only [Fin.tail, Function.comp_def]
            rw [← Fin.succ_castSucc]
            by_cases hk1 : k = j.castSucc
            · subst hk1; simp
            · by_cases hk2 : k = j.succ
              · subst hk2; simp
              · have h1 : k.succ ≠ j.castSucc.succ := fun h ↦ hk1 (Fin.succ_injective _ h)
                have h2 : k.succ ≠ j.succ.succ := fun h ↦ hk2 (Fin.succ_injective _ h)
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          have h0 : (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = v 0 := by
            simp only [Function.comp_def]; rw [← Fin.succ_castSucc]
            have h1 : (0 : Fin (n + 3)) ≠ j.castSucc.succ := (Fin.succ_ne_zero _).symm
            have h2 : (0 : Fin (n + 3)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [(hcd2.differentiable (by simp) x).iteratedFDeriv_succ_apply_left',
            (hcd2.differentiable (by simp) x).iteratedFDeriv_succ_apply_left', h0, htail,
            funext hpt]
  have hswap : ∀ (m : ℕ) (x : E) (a b : Fin m) (v : Fin m → E),
      iteratedFDeriv ℝ m H x (v ∘ Equiv.swap a b) = iteratedFDeriv ℝ m H x v := by
    intro m x a b
    have hlt : ∀ {p q : Fin m}, p < q → ∀ v : Fin m → E,
        iteratedFDeriv ℝ m H x (v ∘ Equiv.swap p q) = iteratedFDeriv ℝ m H x v := by
      intro p q hpq
      induction hd : (q.val - p.val) generalizing p q with
      | zero => omega
      | succ d ih =>
          intro v
          cases m with
          | zero => exact Fin.elim0 p
          | succ m1 =>
              cases m1 with
              | zero => omega
              | succ n =>
                  by_cases hd0 : d = 0
                  · subst hd0
                    let p' : Fin (n + 1) := ⟨p.val, by omega⟩
                    have hp_eq : p = p'.castSucc := Fin.ext rfl
                    have hq_eq : q = p'.succ := Fin.ext (by simp [p']; omega)
                    rw [hp_eq, hq_eq]; exact hadj n x p' v
                  · let p1 : Fin (n + 2) := ⟨p.val + 1, by omega⟩
                    let p' : Fin (n + 1) := ⟨p.val, by omega⟩
                    have hp_eq : p = p'.castSucc := Fin.ext rfl
                    have hp1_eq : p1 = p'.succ := Fin.ext rfl
                    have hconj : Equiv.swap p q =
                        Equiv.swap p p1 * Equiv.swap p1 q * Equiv.swap p p1 := by
                      ext r
                      have hpq_ne : p ≠ q := ne_of_lt hpq
                      have hpp1_ne : p ≠ p1 := by simp [Fin.ext_iff, p1]
                      have hp1q_ne : p1 ≠ q := by simp [Fin.ext_iff, p1]; omega
                      by_cases hrp : r = p
                      · subst hrp; simp [Equiv.swap_apply_of_ne_of_ne hpq_ne.symm hp1q_ne.symm]
                      · by_cases hrq : r = q
                        · subst hrq; simp [Equiv.swap_apply_of_ne_of_ne hpq_ne.symm hp1q_ne.symm]
                        · by_cases hrp1 : r = p1
                          · subst hrp1
                            simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                              Equiv.swap_apply_right,
                              Equiv.swap_apply_of_ne_of_ne hpp1_ne.symm hp1q_ne,
                              Equiv.swap_apply_of_ne_of_ne hpp1_ne hpq_ne, Equiv.swap_apply_left]
                          · simp [Equiv.swap_apply_of_ne_of_ne hrp hrq,
                              Equiv.swap_apply_of_ne_of_ne hrp hrp1,
                              Equiv.swap_apply_of_ne_of_ne hrp1 hrq]
                    have h1 : ∀ w, iteratedFDeriv ℝ (n + 2) H x (w ∘ Equiv.swap p p1) =
                        iteratedFDeriv ℝ (n + 2) H x w := fun w ↦ by
                      rw [hp_eq, hp1_eq]; exact hadj n x p' w
                    have h2 : ∀ w, iteratedFDeriv ℝ (n + 2) H x (w ∘ Equiv.swap p1 q) =
                        iteratedFDeriv ℝ (n + 2) H x w :=
                      ih (by simp [Fin.lt_def, p1]; omega) (by simp [p1]; omega)
                    rw [hconj]
                    change iteratedFDeriv ℝ (n + 2) H x
                      (((v ∘ Equiv.swap p p1) ∘ Equiv.swap p1 q) ∘ Equiv.swap p p1) = _
                    rw [h1, h2, h1]
    intro v
    rcases lt_trichotomy a b with h | rfl | h
    · exact hlt h v
    · simp
    · rw [Equiv.swap_comm]; exact hlt h v
  intro m x σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro v; rfl
  | swap_mul σ a b _ ih =>
      intro v
      change iteratedFDeriv ℝ m H x ((v ∘ Equiv.swap a b) ∘ σ) = _
      rw [ih, hswap m x a b v]

/-- Operator-norm bound for a symmetric multilinear map `L` from its diagonal bound
`|L (fun _ ↦ v)| ≤ B * ‖v‖ ^ n` via the `±1` polarization identity. -/
private lemma norm_le_of_symmetric_diag_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → E), L (v ∘ σ) = L v)
    {B : ℝ} (hB : 0 ≤ B) (hdiag : ∀ v : E, |L (fun _ ↦ v)| ≤ B * ‖v‖ ^ n) :
    ‖L‖ ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) * B := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine L.opNorm_le_bound (by positivity) fun m ↦ ?_
  by_cases hm0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hm0
    have hL0 : L m = 0 := L.map_coord_zero i hi
    rw [hL0, norm_zero]; positivity
  · push Not at hm0
    let u : Fin n → E := fun i ↦ (‖m i‖)⁻¹ • m i
    have hu_norm (i : Fin n) : ‖u i‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hm0 i))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hm0 i))]
    have hL_scale : L m = (∏ i : Fin n, ‖m i‖) * L u := by
      have hm_eq : m = fun i ↦ ‖m i‖ • u i := funext fun i ↦ by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hm0 i))]
      conv_lhs => rw [hm_eq]
      simpa [smul_eq_mul] using L.map_smul_univ (fun i ↦ ‖m i‖) u
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hsgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
    have hsgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    have hpol : ((2 : ℝ) ^ n * (n.factorial : ℝ)) * L u =
        ∑ ε : Fin n → Bool, (∏ i : Fin n, sgn (ε i)) *
          L (fun _ ↦ ∑ i : Fin n, sgn (ε i) • u i) := by
      have hexp (ε : Fin n → Bool) :
          L (fun _ ↦ ∑ i : Fin n, sgn (ε i) • u i) =
            ∑ f : Fin n → Fin n, (∏ j : Fin n, sgn (ε (f j))) * L (u ∘ f) := by
        have h1 := L.toMultilinearMap.map_sum_finset (fun _ i ↦ sgn (ε i) • u i)
          (fun _ : Fin n ↦ Finset.univ)
        simp only [Fintype.piFinset_univ] at h1
        change L.toMultilinearMap (fun _ ↦ ∑ i : Fin n, sgn (ε i) • u i) = _
        rw [h1]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        simpa [Function.comp_def, smul_eq_mul] using L.map_smul_univ (fun j ↦ sgn (ε (f j))) (u ∘ f)
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoeff (f : Fin n → Fin n) :
          (∑ ε : Fin n → Bool, (∏ i : Fin n, sgn (ε i)) *
            ((∏ j : Fin n, sgn (ε (f j))) * L (u ∘ f))) =
          if Function.Injective f then (2 : ℝ) ^ n * L u else 0 := by
        have hpull : (∑ ε : Fin n → Bool, (∏ i : Fin n, sgn (ε i)) *
            ((∏ j : Fin n, sgn (ε (f j))) * L (u ∘ f))) =
            (∑ ε : Fin n → Bool, (∏ i : Fin n, sgn (ε i)) * (∏ j : Fin n, sgn (ε (f j)))) *
              L (u ∘ f) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull]
        split_ifs with hinj
        · have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
          let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
          have hLσ : L (u ∘ f) = L u := hsym σ u
          have hprod1 (ε : Fin n → Bool) :
              (∏ i : Fin n, sgn (ε i)) * (∏ j : Fin n, sgn (ε (f j))) = 1 := by
            have hre : ∏ j : Fin n, sgn (ε (f j)) = ∏ i : Fin n, sgn (ε i) :=
              Fintype.prod_bijective f hbij _ _ fun _ ↦ rfl
            rw [hre, ← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun i _ ↦ hsgn_sq (ε i)
          simp only [hprod1, hLσ, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]
        · have hnsurj : ¬Function.Surjective f := fun hs ↦
            hinj ((Finite.injective_iff_surjective).mpr hs)
          obtain ⟨i₀, hi₀⟩ := not_forall.mp hnsurj
          have h0 : ∑ ε : Fin n → Bool,
              (∏ i : Fin n, sgn (ε i)) * (∏ j : Fin n, sgn (ε (f j))) = 0 := by
            let flip : (Fin n → Bool) → (Fin n → Bool) := fun ε ↦ Function.update ε i₀ (!(ε i₀))
            have hflip_inv : Function.Involutive flip := fun ε ↦ by
              funext i; by_cases hi : i = i₀ <;> simp [flip, hi]
            have hflip_neg (ε : Fin n → Bool) :
                (∏ i : Fin n, sgn (flip ε i)) * (∏ j : Fin n, sgn (flip ε (f j))) =
                  -((∏ i : Fin n, sgn (ε i)) * (∏ j : Fin n, sgn (ε (f j)))) := by
              have hsecond : ∏ j : Fin n, sgn (flip ε (f j)) = ∏ j : Fin n, sgn (ε (f j)) :=
                Finset.prod_congr rfl fun j _ ↦ by
                  have hne : f j ≠ i₀ := fun h ↦ hi₀ ⟨j, h⟩
                  simp [flip, hne]
              have hfirst : ∏ i : Fin n, sgn (flip ε i) = -∏ i : Fin n, sgn (ε i) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                have herase : ∏ i ∈ Finset.univ.erase i₀, sgn (flip ε i) =
                    ∏ i ∈ Finset.univ.erase i₀, sgn (ε i) :=
                  Finset.prod_congr rfl fun i hi ↦ by simp [flip, Finset.ne_of_mem_erase hi]
                have hneg : sgn (flip ε i₀) = -sgn (ε i₀) := by
                  simp only [flip, Function.update_self]; cases ε i₀ <;> norm_num [sgn]
                rw [herase, hneg, neg_mul]
              rw [hfirst, hsecond, neg_mul]
            have hsum_eq : ∑ ε : Fin n → Bool,
                (∏ i : Fin n, sgn (flip ε i)) * (∏ j : Fin n, sgn (flip ε (f j))) =
                ∑ ε : Fin n → Bool,
                  (∏ i : Fin n, sgn (ε i)) * (∏ j : Fin n, sgn (ε (f j))) :=
              Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ ↦ rfl
            simp_rw [hflip_neg, Finset.sum_neg_distrib] at hsum_eq
            linarith
          rw [h0, zero_mul]
      simp_rw [hcoeff]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun f : Fin n → Fin n ↦ Function.Injective f)).card =
          n.factorial := by
        have h1 : (Finset.univ.filter (fun f : Fin n → Fin n ↦ Function.Injective f)).card =
            Fintype.card (Equiv.Perm (Fin n)) := by
          refine Finset.card_bij (fun f hf ↦ Equiv.ofBijective f
            ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun f₁ _ f₂ _ h ↦ funext fun i ↦ congrArg (fun e : Equiv.Perm (Fin n) ↦ e i) h)
            (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩, by ext; rfl⟩)
        rw [h1, Fintype.card_perm, Fintype.card_fin]
      rw [hcard]; ring
    have hLu_bd : |L u| ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) * B := by
      have hrhs_bd : |∑ ε : Fin n → Bool, (∏ i : Fin n, sgn (ε i)) *
            L (fun _ ↦ ∑ i : Fin n, sgn (ε i) • u i)| ≤
          (2 : ℝ) ^ n * (B * (n : ℝ) ^ n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm (ε : Fin n → Bool) :
            |(∏ i : Fin n, sgn (ε i)) * L (fun _ ↦ ∑ i : Fin n, sgn (ε i) • u i)| ≤
              B * (n : ℝ) ^ n := by
          rw [abs_mul, Finset.abs_prod]
          have hp1 : ∏ i : Fin n, |sgn (ε i)| = 1 := Finset.prod_eq_one fun i _ ↦ hsgn_abs (ε i)
          rw [hp1, one_mul]
          have hnv : ‖∑ i : Fin n, sgn (ε i) • u i‖ ≤ (n : ℝ) := by
            refine (norm_sum_le _ _).trans ?_
            refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
            rw [norm_smul, Real.norm_eq_abs, hsgn_abs, hu_norm, mul_one]
          exact (hdiag _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hnv n) hB)
        refine (Finset.sum_le_sum fun ε _ ↦ hterm ε).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [← hpol, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n * (n.factorial : ℝ))]
        at hrhs_bd
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]
      nlinarith
    rw [hL_scale, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hLu_bd (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Uniform operator-norm bound on `iteratedFDeriv ℝ m (edgeProductTest k) x` for `m ≥ 1`. -/
theorem exists_norm_iteratedFDeriv_edgeProductTest (k m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin k → ℝ, ‖iteratedFDeriv ℝ m (edgeProductTest k) x‖ ≤ C := by
  let C0 : ℝ := 2 * edgeFdbConst k m hm
  have hC0 : 0 ≤ C0 := by have := edgeFdbConst_nonneg k m hm; positivity
  refine ⟨((m : ℝ) ^ m / (m.factorial : ℝ)) * C0, by positivity, fun x ↦ ?_⟩
  refine norm_le_of_symmetric_diag_bound (iteratedFDeriv ℝ m (edgeProductTest k) x)
    (fun σ v ↦ iteratedFDeriv_symmetric_of_contDiff (contDiff_edgeProductTest k) m x σ v)
    hC0 fun v ↦ ?_
  have hdiag : iteratedFDeriv ℝ m (edgeProductTest k) x (fun _ ↦ v) =
      iteratedDeriv m (fun s : ℝ ↦ edgeProductTest k (x + s • v)) 0 := by
    simpa using (iteratedDeriv_comp_add_smul (contDiff_edgeProductTest k) x v m 0).symm
  rw [hdiag]
  rcases eq_or_ne ‖v‖ 0 with hv0 | hvne
  · rw [norm_eq_zero.mp hv0, norm_zero]
    have hm0 : m ≠ 0 := by omega
    have hconst0 : iteratedDeriv m (fun _ : ℝ ↦ edgeProductTest k x) 0 = 0 := by
      cases m with
      | zero => exact absurd rfl hm0
      | succ m' => rw [iteratedDeriv_succ', deriv_const']; exact iteratedDeriv_const_zero
    simp only [smul_zero, add_zero, zero_pow hm0, mul_zero, hconst0, abs_zero, le_rfl]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hvne)
    let w : Fin k → ℝ := ‖v‖⁻¹ • v
    have hw_norm (q : Fin k) : |w q| ≤ 1 := by
      have h1 : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hvne]
      have h2 := norm_le_pi_norm w q
      rwa [Real.norm_eq_abs, h1] at h2
    have hline : (fun s : ℝ ↦ edgeProductTest k (x + s • v)) =
        fun s : ℝ ↦ edgeProductTest k (x + (‖v‖ * s) • w) := by
      funext s; simp only [w, smul_smul]; congr 2
      rw [mul_comm ‖v‖ s, mul_assoc, mul_inv_cancel₀ hvne, mul_one]
    have hcd : ContDiff ℝ m (fun u : ℝ ↦ edgeProductTest k (x + u • w)) :=
      ((contDiff_edgeProductTest k).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))).of_le (by exact_mod_cast le_top)
    have hscale := congrFun (iteratedDeriv_comp_const_mul hcd ‖v‖) 0
    simp only [mul_zero] at hscale
    rw [hline, hscale, abs_mul, abs_pow, abs_of_pos hv_pos, mul_comm]
    have hfdb := (Classical.choose_spec (exists_faaDiBruno_bound_edgeProductTest k m hm)).2
      (fun u q ↦ (x + u • w) q)
      (fun q ↦ (contDiff_const.add (contDiff_id.mul contDiff_const)).of_le
        (by exact_mod_cast le_top)) 0 1 zero_le_one fun q j hj ↦ by
        obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
        have hlin : (fun u : ℝ ↦ (x + u • w) q) = fun u ↦ x q + u * w q := by
          funext u; simp [smul_eq_mul]
        rw [hlin]
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · rw [iteratedDeriv_one]
          have hd : HasDerivAt (fun u : ℝ ↦ x q + u * w q) (w q) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w q)).const_add (x q)
          rw [hd.deriv]; exact hw_norm q
        · have h0 : iteratedDeriv j (fun u : ℝ ↦ x q + u * w q) 0 = 0 := by
            have hj2' : j = (j - 2) + 2 := by omega
            rw [hj2', iteratedDeriv_succ', iteratedDeriv_succ']
            have hd1 : deriv (fun u : ℝ ↦ x q + u * w q) = fun _ ↦ w q :=
              funext fun u ↦ by simp
            rw [hd1, deriv_const']; exact iteratedDeriv_const_zero
          rw [h0, abs_zero]; exact zero_le_one
    rw [one_pow] at hfdb
    exact mul_le_mul_of_nonneg_right (hfdb.trans_eq (by dsimp only [C0]; unfold edgeFdbConst; ring))
      (by positivity)

/-- Uniform operator-norm bound on `iteratedFDeriv ℝ n (edgeProductTestPartial k r) x`. -/
theorem exists_norm_iteratedFDeriv_edgeProductTestPartial (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin k) (x : Fin k → ℝ),
      ‖iteratedFDeriv ℝ n (edgeProductTestPartial k r) x‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_edgeProductTest k (n + 1) (Nat.succ_pos n)
  refine ⟨C, hC, fun r x ↦ ?_⟩
  have hrel (y : Fin k → ℝ) (v : Fin n → (Fin k → ℝ)) :
      iteratedFDeriv ℝ n (edgeProductTestPartial k r) y v =
        iteratedFDeriv ℝ (n + 1) (edgeProductTest k) y (Fin.snoc v (Pi.single r (1 : ℝ))) := by
    have heq : edgeProductTestPartial k r =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))) ∘
          (fderiv ℝ (edgeProductTest k)) :=
      funext fun z ↦ edgeProductTestPartial_eq_fderiv k r z
    have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (edgeProductTest k)) :=
      (contDiff_infty_iff_fderiv.mp (contDiff_edgeProductTest k)).2
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))).iteratedFDeriv_comp_left
      ((hfd_cd.of_le (by exact_mod_cast le_top)).contDiffAt (x := y)) (i := n) le_rfl
    rw [heq]
    have h1 := congrArg
      (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin k → ℝ) ℝ ↦ L v) hclm
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply] at h1
    rw [h1]
    rw [iteratedFDeriv_succ_apply_right]
    simp [Fin.init_snoc, Fin.snoc_last]
  refine (iteratedFDeriv ℝ n (edgeProductTestPartial k r) x).opNorm_le_bound hC fun v ↦ ?_
  rw [hrel x v]
  let e_r : Fin k → ℝ := Pi.single r (1 : ℝ)
  let sv : Fin (n + 1) → Fin k → ℝ := Fin.snoc (α := fun _ ↦ Fin k → ℝ) v e_r
  have h2 := (iteratedFDeriv ℝ (n + 1) (edgeProductTest k) x).le_opNorm sv
  have hprod : ∏ i : Fin (n + 1), ‖sv i‖ = (∏ i : Fin n, ‖v i‖) * ‖e_r‖ := by
    rw [Fin.prod_univ_castSucc]
    simp only [sv, Fin.snoc_castSucc, Fin.snoc_last]
  have hsingle : ‖e_r‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro q; by_cases hqr : q = r <;> simp [e_r, hqr]
  rw [hprod] at h2
  refine h2.trans ?_
  calc ‖iteratedFDeriv ℝ (n + 1) (edgeProductTest k) x‖ * ((∏ i : Fin n, ‖v i‖) * ‖e_r‖)
      ≤ C * ((∏ i : Fin n, ‖v i‖) * 1) := by gcongr; exact hbd x
    _ = C * ∏ i : Fin n, ‖v i‖ := by rw [mul_one]

/-- Chosen uniform bound on `‖iteratedFDeriv ℝ n (edgeProductTestPartial k r) x‖`. -/
def edgePartialFDerivBound (k n : ℕ) : ℝ :=
  Classical.choose (exists_norm_iteratedFDeriv_edgeProductTestPartial k n)

theorem edgePartialFDerivBound_nonneg (k n : ℕ) : 0 ≤ edgePartialFDerivBound k n :=
  (Classical.choose_spec (exists_norm_iteratedFDeriv_edgeProductTestPartial k n)).1

theorem norm_iteratedFDeriv_edgeProductTestPartial_le (k n : ℕ) (r : Fin k) (x : Fin k → ℝ) :
    ‖iteratedFDeriv ℝ n (edgeProductTestPartial k r) x‖ ≤ edgePartialFDerivBound k n :=
  (Classical.choose_spec (exists_norm_iteratedFDeriv_edgeProductTestPartial k n)).2 r x

/-- Maximum of `edgePartialFDerivBound k i` for `i ≤ 3`. -/
def edgePartialFDerivMax3 (k : ℕ) : ℝ :=
  max (max (edgePartialFDerivBound k 0) (edgePartialFDerivBound k 1))
    (max (edgePartialFDerivBound k 2) (edgePartialFDerivBound k 3))

theorem edgePartialFDerivMax3_nonneg (k : ℕ) : 0 ≤ edgePartialFDerivMax3 k :=
  (edgePartialFDerivBound_nonneg k 0).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem norm_iteratedFDeriv_edgeProductTestPartial_le_max3 {k i : ℕ} (hi : i ≤ 3)
    (r : Fin k) (x : Fin k → ℝ) :
    ‖iteratedFDeriv ℝ i (edgeProductTestPartial k r) x‖ ≤ edgePartialFDerivMax3 k := by
  have h := norm_iteratedFDeriv_edgeProductTestPartial_le k i r x
  unfold edgePartialFDerivMax3
  interval_cases i
  · exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma norm_iteratedFDeriv_eq_norm_iteratedDeriv_etd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : ℝ → E) (t : ℝ) :
    ‖iteratedFDeriv ℝ n f t‖ = ‖iteratedDeriv n f t‖ := by
  apply le_antisymm
  · refine (iteratedFDeriv ℝ n f t).opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    have hm : m = fun i ↦ m i • (1 : ℝ) := funext fun i ↦ by simp
    conv_lhs => rw [hm]
    rw [(iteratedFDeriv ℝ n f t).map_smul_univ m (fun _ ↦ 1), norm_smul, Real.norm_eq_abs,
      Finset.abs_prod, ← iteratedDeriv_eq_iteratedFDeriv, mul_comm]
    rfl
  · rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa using (iteratedFDeriv ℝ n f t).le_opNorm (fun _ : Fin n ↦ (1 : ℝ))

private lemma iteratedDeriv_sum_etd {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hg : ∀ i ∈ s, ContDiffAt ℝ n (g i) t) :
    iteratedDeriv n (fun u ↦ ∑ i ∈ s, g i u) t = ∑ i ∈ s, iteratedDeriv n (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact iteratedDeriv_const_zero
  | @insert a s ha ih =>
      have heq : (fun u ↦ ∑ i ∈ insert a s, g i u) = fun u ↦ g a u + ∑ i ∈ s, g i u :=
        funext fun u ↦ Finset.sum_insert ha
      have hcd_s : ContDiffAt ℝ n (fun u ↦ ∑ i ∈ s, g i u) t :=
        ContDiffAt.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      rw [heq, Finset.sum_insert ha,
        iteratedDeriv_fun_add (hg a (Finset.mem_insert_self _ _)) hcd_s,
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Scaled Faà di Bruno composition bound for any `C^∞` `H : (Fin k → ℝ) → ℝ` via
`norm_iteratedFDeriv_comp_le`. -/
theorem abs_iteratedDeriv_comp_pi_le {k n : ℕ} {H : (Fin k → ℝ) → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {f : ℝ → Fin k → ℝ} (hf : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ f t q)) (t : ℝ)
    {B D : ℝ} (hD : 0 ≤ D)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i H (f t)‖ ≤ B)
    (hf_bd : ∀ q, ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i (fun s ↦ f s q) t| ≤ D ^ i) :
    |iteratedDeriv n (fun s ↦ H (f s)) t| ≤ (n.factorial : ℝ) * B * D ^ n := by
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_pi.mpr hf
  have h1 : |iteratedDeriv n (H ∘ f) t| = ‖iteratedFDeriv ℝ n (H ∘ f) t‖ := by
    rw [← Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv_etd]
  rw [show (fun s ↦ H (f s)) = H ∘ f from rfl, h1]
  refine norm_iteratedFDeriv_comp_le hH hf_cd (by simp) t hB fun i hi1 hin ↦ ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv_etd, pi_norm_le_iff_of_nonneg (pow_nonneg hD i)]
  intro q
  have h3 : (iteratedDeriv i f t) q = iteratedDeriv i (fun s ↦ f s q) t := by
    let pCLM : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) q
    have hclm := pCLM.iteratedFDeriv_comp_left
      ((hf_cd.of_le (by exact_mod_cast le_top)).contDiffAt (x := t)) (i := i) le_rfl
    have h4 := congrArg
      (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) hclm
    simpa [pCLM, Function.comp_def, iteratedDeriv_eq_iteratedFDeriv] using h4.symm
  rw [h3, Real.norm_eq_abs]
  exact hf_bd q i hi1 hin

/-- Continuity of `x ↦ iteratedDeriv n (H ∘ f x) 0` for any `C^∞` `H : (Fin k → ℝ) → ℝ`. -/
theorem continuous_iteratedDeriv_comp_pi {X : Type*} [TopologicalSpace X] {k : ℕ}
    {f : X → ℝ → Fin k → ℝ}
    (hf_cd : ∀ x q, ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ f x t q))
    (hf_cont : ∀ q j, Continuous fun x ↦ iteratedDeriv j (fun t ↦ f x t q) 0) :
    ∀ (n : ℕ) (H : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) H →
      Continuous fun x ↦ iteratedDeriv n (fun t ↦ H (f x t)) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro H hH
      cases n with
      | zero =>
          simp only [iteratedDeriv_zero]
          exact hH.continuous.comp (continuous_pi fun q ↦ by
            simpa [iteratedDeriv_zero] using hf_cont q 0)
      | succ m =>
          have hderiv_eq (x : X) (t : ℝ) :
              deriv (fun s ↦ H (f x s)) t =
                ∑ q : Fin k, fderiv ℝ H (f x t) (Pi.single q 1) *
                  deriv (fun s ↦ f x s q) t := by
            have hfx_d : HasDerivAt (f x) (fun q ↦ deriv (fun s ↦ f x s q) t) t := by
              rw [hasDerivAt_pi]
              exact fun q ↦ ((hf_cd x q).differentiable (by simp) t).hasDerivAt
            have hcomp :=
              ((hH.differentiable (by simp) (f x t)).hasFDerivAt).comp_hasDerivAt t hfx_d
            change deriv (H ∘ f x) t = _
            rw [hcomp.deriv]
            have hvec : (fun q : Fin k ↦ deriv (fun s ↦ f x s q) t) =
                ∑ q : Fin k, deriv (fun s ↦ f x s q) t • Pi.single q (1 : ℝ) := by
              funext q; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hvec]
            simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
          have hHq_cd (q : Fin k) :
              ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ H y (Pi.single q 1)) := by
            have hc := (ContinuousLinearMap.apply ℝ ℝ (Pi.single q (1 : ℝ))).contDiff.comp
              (contDiff_infty_iff_fderiv.mp hH).2
            exact hc
          have heq : (fun x : X ↦ iteratedDeriv (m + 1) (fun t ↦ H (f x t)) 0) =
              fun x ↦ ∑ q : Fin k, ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                iteratedDeriv i (fun t ↦ fderiv ℝ H (f x t) (Pi.single q 1)) 0 *
                iteratedDeriv (m - i + 1) (fun t ↦ f x t q) 0 := by
            funext x
            rw [iteratedDeriv_succ', funext (hderiv_eq x),
              iteratedDeriv_sum_etd Finset.univ
                (fun q t ↦ fderiv ℝ H (f x t) (Pi.single q 1) * deriv (fun s ↦ f x s q) t) m 0
                fun q _ ↦ ((((hHq_cd q).comp (contDiff_pi.mpr (hf_cd x))).mul
                  (contDiff_infty_iff_deriv.mp (hf_cd x q)).2).of_le
                  (by exact_mod_cast le_top)).contDiffAt]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hmul_eq := iteratedDeriv_fun_mul
              (((hHq_cd q).comp (contDiff_pi.mpr (hf_cd x))).of_le
                (by exact_mod_cast le_top)).contDiffAt
              (((contDiff_infty_iff_deriv.mp (hf_cd x q)).2).of_le
                (by exact_mod_cast le_top)).contDiffAt (n := m) (x := 0)
            change iteratedDeriv m
              (fun t ↦ ((fun y ↦ fderiv ℝ H y (Pi.single q 1)) ∘ f x) t *
                deriv (fun s ↦ f x s q) t) 0 = _
            rw [hmul_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← iteratedDeriv_succ']; rfl
          rw [heq]
          refine continuous_sum_finset_etd fun q _ ↦ continuous_sum_finset_etd fun i hi ↦ ?_
          have him : i < m + 1 := Finset.mem_range.mp hi
          exact (continuous_const.mul (ih i him _ (hHq_cd q))).mul (hf_cont q (m - i + 1))

end EdgeTestDerivatives

/-! ### Section 2: Spectral-Edge Point Set and Partial-Composition Bounds -/
section PartialCompBounds

/-- The finite set of complex spectral points `{E₁ r + iη, E₂ r + iη | r : Fin k}`. -/
def edgePts {k : ℕ} (E₁ E₂ : Fin k → ℝ) (η : ℝ) : Finset ℂ :=
  Finset.univ.image (fun r : Fin k ↦ (E₁ r : ℂ) + Complex.I * (η : ℂ)) ∪
  Finset.univ.image (fun r : Fin k ↦ (E₂ r : ℂ) + Complex.I * (η : ℂ))

theorem edgePts_def {k : ℕ} (E₁ E₂ : Fin k → ℝ) (η : ℝ) :
    edgePts E₁ E₂ η =
      Finset.univ.image (fun r : Fin k ↦ (E₁ r : ℂ) + Complex.I * (η : ℂ)) ∪
      Finset.univ.image (fun r : Fin k ↦ (E₂ r : ℂ) + Complex.I * (η : ℂ)) := by rfl

@[simp]
theorem mem_edgePts_left {k : ℕ} (E₁ E₂ : Fin k → ℝ) (η : ℝ) (r : Fin k) :
    (E₁ r : ℂ) + Complex.I * (η : ℂ) ∈ edgePts E₁ E₂ η :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))

@[simp]
theorem mem_edgePts_right {k : ℕ} (E₁ E₂ : Fin k → ℝ) (η : ℝ) (r : Fin k) :
    (E₂ r : ℂ) + Complex.I * (η : ℂ) ∈ edgePts E₁ E₂ η :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))

theorem edgePts_im {k : ℕ} (E₁ E₂ : Fin k → ℝ) (η : ℝ) {z : ℂ} (hz : z ∈ edgePts E₁ E₂ η) :
    z.im = η := by
  rcases Finset.mem_union.mp hz with h | h <;>
    (obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h; simp)

theorem edgePts_re_ge {k : ℕ} {E₁ E₂ : Fin k → ℝ} {η c : ℝ}
    (hE₁ : ∀ r, c ≤ E₁ r) (hE₂ : ∀ r, c ≤ E₂ r) {z : ℂ} (hz : z ∈ edgePts E₁ E₂ η) :
    c ≤ z.re := by
  rcases Finset.mem_union.mp hz with h | h
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h; simpa using hE₁ r
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h; simpa using hE₂ r

theorem card_edgePts_le {k : ℕ} (E₁ E₂ : Fin k → ℝ) (η : ℝ) :
    (edgePts E₁ E₂ η).card ≤ 2 * k := by
  calc (edgePts E₁ E₂ η).card
      ≤ (Finset.univ.image (fun r : Fin k ↦ (E₁ r : ℂ) + Complex.I * (η : ℂ))).card +
        (Finset.univ.image (fun r : Fin k ↦ (E₂ r : ℂ) + Complex.I * (η : ℂ))).card :=
        Finset.card_union_le _ _
    _ ≤ Finset.univ.card + Finset.univ.card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * k := by simp [two_mul]

theorem isHermitian_of_elem {N : ℕ} {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
    B.IsHermitian :=
  hB.elim (fun h ↦ h ▸ Matrix.isHermitian_symmElementary a j)
    (fun h ↦ h ▸ Matrix.isHermitian_skewHermitianElementary a j)

theorem abs_iteratedDeriv_smoothedEdgeCount_le_opNorm {N : ℕ}
    {Y B : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |iteratedDeriv m (fun s : ℝ ↦ smoothedEdgeCount (Y + s • B) E₁ E₂ η) t| ≤
      ((m - 1).factorial : ℝ) * (2 * (N : ℝ) * (η⁻¹ * ‖B‖) ^ m) := by
  rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow hY hB E₁ E₂ hη hm t, abs_mul]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hcoeff : |(-1 : ℝ) ^ m * ((m - 1).factorial : ℝ) / Real.pi| ≤ ((m - 1).factorial : ℝ) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
    exact div_le_self (Nat.cast_nonneg _) hpi
  have hYt : (Y + t • B).IsHermitian := hY.add (hB.smul (by simp [IsSelfAdjoint]))
  have htr_bd (E : ℝ) :
      ‖(((Y + t • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace‖ ≤
        (N : ℝ) * (η⁻¹ * ‖B‖) ^ m := by
    have hG_op : ‖(Y + t • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹‖ ≤ η⁻¹ := by
      simpa [abs_of_pos hη] using hYt.l2_opNorm_inv_sub_smul_one_le
        (z := (E : ℂ) + Complex.I * (η : ℂ)) (by simpa using hη.ne')
    have hpow : ‖((Y + t • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m‖ ≤
        (η⁻¹ * ‖B‖) ^ m :=
      (norm_pow_le' _ hm).trans <| pow_le_pow_left₀ (norm_nonneg _)
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hG_op (norm_nonneg B))) m
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (η⁻¹ * ‖B‖) ^ m) fun u _ ↦
      (Matrix.norm_apply_le_l2_opNorm _ u u).trans hpow).trans_eq (by simp)
  have him : |((((Y + t • B - ((E₂ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace -
      (((Y + t • B - ((E₁ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace).im| ≤
      2 * (N : ℝ) * (η⁻¹ * ‖B‖) ^ m :=
    (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [htr_bd E₂, htr_bd E₁]))
  exact mul_le_mul hcoeff him (abs_nonneg _) (Nat.cast_nonneg _)

theorem continuous_iteratedDeriv_smoothedEdgeCount_hermPart {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (j : ℕ) :
    Continuous fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv j (fun t : ℝ ↦ smoothedEdgeCount (hermPart Y + t • B) E₁ E₂ η) 0 := by
  cases j with
  | zero =>
      simp only [iteratedDeriv_zero, zero_smul, add_zero]
      exact (continuous_smoothedEdgeCount_hermitian (N := N) E₁ E₂ hη).comp
        (continuous_hermPart.subtype_mk isHermitian_hermPart)
  | succ m =>
      have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
          iteratedDeriv (m + 1) (fun t : ℝ ↦ smoothedEdgeCount (hermPart Y + t • B) E₁ E₂ η) 0) =
          fun Y ↦ (-1 : ℝ) ^ (m + 1) * ((m.factorial : ℝ)) / Real.pi *
            ((((hermPart Y - ((E₂ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ (m + 1)).trace -
             (((hermPart Y - ((E₁ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ (m + 1)).trace).im := by
        funext Y
        have h := iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (isHermitian_hermPart Y) hB
          E₁ E₂ hη (Nat.succ_pos m) 0
        simpa only [zero_smul, add_zero, Nat.succ_eq_add_one, Nat.add_sub_cancel] using h
      rw [heq]
      let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
        (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
      have htr (E : ℝ) : Continuous fun Y : Matrix (Fin N) (Fin N) ℂ ↦
          (((hermPart Y - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ (m + 1)).trace :=
        trCLM.continuous.comp <|
          ((continuous_resolvent_hermPart (N := N) (z := (E : ℂ) + Complex.I * (η : ℂ))
            (by simpa using hη.ne')).mul continuous_const).pow (m + 1)
      exact continuous_const.mul (Complex.continuous_im.comp ((htr E₂).sub (htr E₁)))

/-- Rescaled `m`-th derivative bound for `edgeProductTest k ∘ f`. -/
theorem abs_iteratedDeriv_edgeProductTest_comp_scale {k m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → Fin k → ℝ} (hf : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ f u q))
    {t D : ℝ} (hD : 0 ≤ D)
    (hbd : ∀ q, ∀ j ∈ Finset.Icc 1 m, |iteratedDeriv j (fun u ↦ f u q) t| ≤ D ^ j) :
    |iteratedDeriv m (fun u ↦ edgeProductTest k (f u)) t| ≤ 2 * edgeFdbConst k m hm * D ^ m := by
  have hspec := (Classical.choose_spec (exists_faaDiBruno_bound_edgeProductTest k m hm)).2
  rcases hD.eq_or_lt with rfl | hDpos
  · have h0 := hspec f (fun q ↦ (hf q).of_le (by simp)) t 0 le_rfl fun q j hj ↦ by
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simpa [zero_pow hj0] using hbd q j hj
    have hm0 : m ≠ 0 := by omega
    simpa [zero_pow hm0] using h0
  · let g : ℝ → Fin k → ℝ := fun s q ↦ f (t + D⁻¹ * s) q
    have hshift (h : ℝ → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (j : ℕ) :
        iteratedDeriv j (fun s : ℝ ↦ h (t + D⁻¹ * s)) 0 = D⁻¹ ^ j * iteratedDeriv j h t := by
      have hcd : ContDiff ℝ j (fun u : ℝ ↦ h (t + u)) :=
        (hh.comp (contDiff_const.add contDiff_id)).of_le (by simp)
      have h2 := congrFun (iteratedDeriv_comp_const_mul hcd D⁻¹) 0
      simp only [mul_zero] at h2
      rw [h2, iteratedDeriv_comp_const_add]; simp
    have hg : ∀ q, ContDiff ℝ m (fun s ↦ g s q) := fun q ↦
      ((hf q).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le (by simp)
    have h1 := hspec g hg 0 1 zero_le_one fun q j hj ↦ by
      dsimp only [g]
      rw [hshift (fun u ↦ f u q) (hf q) j, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hDpos)]
      calc D⁻¹ ^ j * |iteratedDeriv j (fun u ↦ f u q) t|
          ≤ D⁻¹ ^ j * D ^ j := mul_le_mul_of_nonneg_left (hbd q j hj) (by positivity)
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hDpos.ne', one_pow]
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ edgeProductTest k (f u)) :=
      (contDiff_edgeProductTest k).comp (contDiff_pi.mpr hf)
    have hcomp : (fun s : ℝ ↦ edgeProductTest k (g s)) =
        fun s ↦ (fun u ↦ edgeProductTest k (f u)) (t + D⁻¹ * s) := rfl
    rw [hcomp, hshift (fun u ↦ edgeProductTest k (f u)) hF_cd m, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr hDpos), one_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hDpos.le m)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hDpos.ne', one_pow, one_mul] at hmul
    exact hmul.trans_eq (by unfold edgeFdbConst; ring)

/-- Unified good-set (`M`) and global (`η⁻¹`) bounds on `m`-th directional derivatives (`1 ≤ m ≤ 5`)
of `edgeProductTest k ∘ smoothedEdgeCount`. -/
theorem abs_iteratedDeriv_edgeProductTest_elem_le {N k : ℕ} (E₁ E₂ : Fin k → ℝ)
    {η : ℝ} (hη : 0 < η) {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (t : ℝ) :
    (∀ (M : ℝ), (∀ w ∈ edgePts E₁ E₂ η, ∀ u v, ‖(Y + t • B - w • 1)⁻¹ u v‖ ≤ M) → 0 ≤ M →
      |iteratedDeriv m (fun s : ℝ ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (Y + s • B) (E₁ q) (E₂ q) η)) t| ≤
        2 * edgeFdbConst k m hm1 * (32 * M) ^ m) ∧
    |iteratedDeriv m (fun s : ℝ ↦ edgeProductTest k
      (fun q ↦ smoothedEdgeCount (Y + s • B) (E₁ q) (E₂ q) η)) t| ≤
      2 * edgeFdbConst k m hm1 * 32 ^ m * η⁻¹ ^ m := by
  have hB := isHermitian_of_elem hB_elem
  have hM_bd : ∀ (M : ℝ), (∀ w ∈ edgePts E₁ E₂ η, ∀ u v, ‖(Y + t • B - w • 1)⁻¹ u v‖ ≤ M) →
      0 ≤ M → |iteratedDeriv m (fun s : ℝ ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (Y + s • B) (E₁ q) (E₂ q) η)) t| ≤
        2 * edgeFdbConst k m hm1 * (32 * M) ^ m := fun M hGM hM ↦
    abs_iteratedDeriv_edgeProductTest_comp_scale hm1
      (fun q ↦ contDiff_smoothedEdgeCount_add_smul hY hB (E₁ q) (E₂ q) hη)
      (by positivity) fun q i hi ↦ by
        obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
        have hb := abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound hY hB hB_elem
          (E₁ q) (E₂ q) hη hM hi1 t (hGM _ (mem_edgePts_left E₁ E₂ η q))
          (hGM _ (mem_edgePts_right E₁ E₂ η q))
        have hnum : ((i - 1).factorial : ℝ) * 2 ^ (i + 1) ≤ 32 ^ i := by
          have hi5 : i ≤ 5 := him.trans hm5; interval_cases i <;> norm_num
        exact hb.trans (by
          calc _ ≤ 32 ^ i * M ^ i := mul_le_mul_of_nonneg_right hnum (pow_nonneg hM i)
            _ = (32 * M) ^ i := by rw [mul_pow])
  refine ⟨hM_bd, ?_⟩
  have hYt : (Y + t • B).IsHermitian := hY.add (hB.smul (by simp [IsSelfAdjoint]))
  have hgl := hM_bd η⁻¹ (fun w hw u v ↦ by
    have him : 0 < w.im := by rw [edgePts_im E₁ E₂ η hw]; exact hη
    simpa [edgePts_im E₁ E₂ η hw] using norm_resolvent_apply_le_inv_im hYt him u v)
    (inv_nonneg.mpr hη.le)
  rw [mul_pow] at hgl; linarith

/-- Complete `EdgeGreenUpgrade` regularity, Ward, `m = 2`, good-set, and global derivative bounds
for `ψ(Y) = edgeProductTestPartial k r (smoothedEdgeCount (hermPart Y))`. -/
theorem edgeProductTestPartial_comp_bounds {N k : ℕ} (E₁ E₂ : Fin k → ℝ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (r : Fin k) :
    let pts : Finset ℂ := edgePts E₁ E₂ η
    let ψ : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y ↦
      ((edgeProductTestPartial k r
        (fun q ↦ smoothedEdgeCount (hermPart Y) (E₁ q) (E₂ q) η) : ℝ) : ℂ)
    let C0 : ℝ := edgePartialFDerivMax3 k
    let C1 : ℝ := 4 * (k : ℝ) * edgePartialFDerivMax3 k
    let C2 : ℝ := 40 * edgePartialFDerivMax3 k
    let C3 : ℝ := 6 * edgePartialFDerivMax3 k * 256 ^ 3
    let C_gl : ℝ := 6 * edgePartialFDerivMax3 k * 32 ^ 3
    (∀ Y B, B.IsHermitian → ContDiff ℝ (3 : ℕ∞) fun t : ℝ ↦ ψ (hermPart Y + t • B)) ∧
    Continuous (fun Y ↦ ψ (hermPart Y)) ∧
    (∀ B, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 3,
      Continuous fun Y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ ψ (hermPart Y + t • B)) 0) ∧
    (∀ Y, ‖ψ (hermPart Y)‖ ≤ C0) ∧
    (∀ B, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 3,
      ∃ K, ∀ Y (t : ℝ), ‖iteratedDeriv ℓ (fun s : ℝ ↦ ψ (hermPart Y + s • B)) t‖ ≤ K) ∧
    (∀ {a j : Fin N}, j ≠ a → ∀ B,
      (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ∀ Y, Y.IsHermitian →
        ‖deriv (fun t : ℝ ↦ ψ (Y + t • B)) 0‖ ≤
          C1 * ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖)) ∧
    (∀ {a j : Fin N}, j ≠ a → ∀ B,
      (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ∀ {δ_G : ℝ}, 0 < δ_G → δ_G ≤ 1 / 4 → ∀ Y, Y.IsHermitian →
        Y ∈ edgeResolventGood N pts δ_G →
          ‖iteratedDeriv 2 (fun t : ℝ ↦ ψ (Y + t • B)) 0‖ ≤ C2 * δ_G) ∧
    (∀ a : Fin N, ∀ {δ_G : ℝ}, 0 < δ_G → δ_G ≤ 1 / 4 → ∀ Y, Y.IsHermitian →
      Y ∈ edgeResolventGood N pts δ_G →
        ‖deriv (fun t : ℝ ↦ ψ (Y + t • Matrix.symmElementary a a)) 0‖ ≤ C2 * δ_G) ∧
    (∀ a j : Fin N, ∀ B,
      (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ∀ Y (t : ℝ),
        (∀ w ∈ pts, ∀ u v, ‖(hermPart Y + t • B - w • 1)⁻¹ u v‖ ≤ 8) →
        ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
          ‖iteratedDeriv m (fun s : ℝ ↦ ψ (hermPart Y + s • B)) t‖ ≤ C3) ∧
    (∀ a j : Fin N, ∀ B,
      (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ∀ Y (t : ℝ), ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        ‖iteratedDeriv m (fun s : ℝ ↦ ψ (hermPart Y + s • B)) t‖ ≤ C_gl * η⁻¹ ^ 3) := by
  intro pts ψ C0 C1 C2 C3 C_gl
  have hC0_nn : 0 ≤ C0 := edgePartialFDerivMax3_nonneg k
  have hcd_real (Y B : Matrix (Fin N) (Fin N) ℂ) (hY : Y.IsHermitian) (hB : B.IsHermitian) :
      ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦
        edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η) :=
    (contDiff_edgeProductTestPartial k r).comp (contDiff_pi.mpr fun q ↦
      contDiff_smoothedEdgeCount_add_smul hY hB (E₁ q) (E₂ q) hη)
  have hnorm_iter (Y B : Matrix (Fin N) (Fin N) ℂ) (hY : Y.IsHermitian) (hB : B.IsHermitian)
      (m : ℕ) (t : ℝ) :
      ‖iteratedDeriv m (fun s : ℝ ↦ ψ (Y + s • B)) t‖ =
        |iteratedDeriv m (fun s : ℝ ↦ edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (Y + s • B) (E₁ q) (E₂ q) η)) t| := by
    have heq : (fun s : ℝ ↦ ψ (Y + s • B)) = fun s ↦
        ((edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (Y + s • B) (E₁ q) (E₂ q) η) : ℝ) : ℂ) :=
      funext fun s ↦ by
        dsimp only [ψ]
        rw [hermPart_eq_self (hY.add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq, iteratedDeriv_ofReal_comp (hcd_real Y B hY hB) m t, Complex.norm_real,
      Real.norm_eq_abs]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hη_ge1 : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y B hB
    have heq : (fun t : ℝ ↦ ψ (hermPart Y + t • B)) = fun t ↦
        ((edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (hermPart Y + t • B) (E₁ q) (E₂ q) η) : ℝ) : ℂ) :=
      funext fun t ↦ by
        dsimp only [ψ]
        rw [hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hcd_real _ B (isHermitian_hermPart Y) hB)).of_le
      (by simp)
  · have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ ψ (hermPart Y)) = fun Y ↦
        ((edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (hermPart Y) (E₁ q) (E₂ q) η) : ℝ) : ℂ) :=
      funext fun Y ↦ by dsimp only [ψ]; rw [hermPart_eq_self (isHermitian_hermPart Y)]
    rw [heq]
    exact Complex.continuous_ofReal.comp <|
      (contDiff_edgeProductTestPartial k r).continuous.comp <|
        continuous_pi fun q ↦
          (continuous_smoothedEdgeCount_hermitian (N := N) (E₁ q) (E₂ q) hη).comp
            (continuous_hermPart.subtype_mk isHermitian_hermPart)
  · intro B hB ℓ _
    have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ ψ (hermPart Y + t • B)) 0) = fun Y ↦
        ((iteratedDeriv ℓ (fun t : ℝ ↦ edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (hermPart Y + t • B) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) := by
      funext Y
      have h1 : (fun t : ℝ ↦ ψ (hermPart Y + t • B)) = fun t ↦
          ((edgeProductTestPartial k r
            (fun q ↦ smoothedEdgeCount (hermPart Y + t • B) (E₁ q) (E₂ q) η) : ℝ) : ℂ) :=
        funext fun t ↦ by
          dsimp only [ψ]
          rw [hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))]
      rw [h1, iteratedDeriv_ofReal_comp (hcd_real _ B (isHermitian_hermPart Y) hB) ℓ 0]
    rw [heq]
    exact Complex.continuous_ofReal.comp <|
      continuous_iteratedDeriv_comp_pi
        (fun Y q ↦ contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart Y) hB (E₁ q) (E₂ q) hη)
        (fun q j ↦ continuous_iteratedDeriv_smoothedEdgeCount_hermPart hB (E₁ q) (E₂ q) hη j)
        ℓ (edgeProductTestPartial k r) (contDiff_edgeProductTestPartial k r)
  · intro Y
    dsimp only [ψ]
    rw [hermPart_eq_self (isHermitian_hermPart Y), Complex.norm_real, Real.norm_eq_abs]
    have h0 := norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (i := 0) (by omega) r
      (fun q ↦ smoothedEdgeCount (hermPart Y) (E₁ q) (E₂ q) η)
    simpa [norm_iteratedFDeriv_zero] using h0
  · intro B hB ℓ hℓ
    obtain ⟨hℓ1, hℓ3⟩ := Finset.mem_Ico.mp hℓ
    set D : ℝ := max 1 (4 * (N : ℝ) * (η⁻¹ * ‖B‖))
    have hD_nn : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
    refine ⟨(ℓ.factorial : ℝ) * C0 * D ^ ℓ, fun Y t ↦ ?_⟩
    rw [hnorm_iter _ B (isHermitian_hermPart Y) hB]
    refine abs_iteratedDeriv_comp_pi_le (contDiff_edgeProductTestPartial k r)
      (fun q ↦ contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart Y) hB (E₁ q) (E₂ q) hη)
      t hD_nn (fun i hi ↦ norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (by omega) r _)
      fun q i hi1 hiℓ ↦ ?_
    have hgen := abs_iteratedDeriv_smoothedEdgeCount_le_opNorm (isHermitian_hermPart Y) hB
      (E₁ q) (E₂ q) hη hi1 t
    have hfac : ((i - 1).factorial : ℝ) ≤ 2 := by
      have hi2 : i ≤ 2 := by omega
      interval_cases i <;> norm_num
    rcases eq_or_ne N 0 with rfl | hN0
    · exact hgen.trans (by simp [pow_nonneg hD_nn])
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have h4N : 4 * (N : ℝ) ≤ (4 * (N : ℝ)) ^ i := le_self_pow₀ (by linarith) (by omega)
      calc _ ≤ 2 * (2 * (N : ℝ) * (η⁻¹ * ‖B‖) ^ i) :=
            hgen.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
        _ = 4 * (N : ℝ) * (η⁻¹ * ‖B‖) ^ i := by ring
        _ ≤ (4 * (N : ℝ)) ^ i * (η⁻¹ * ‖B‖) ^ i :=
            mul_le_mul_of_nonneg_right h4N (by positivity)
        _ = (4 * (N : ℝ) * (η⁻¹ * ‖B‖)) ^ i := by rw [← mul_pow]
        _ ≤ D ^ i := pow_le_pow_left₀ (by positivity) (le_max_right _ _) i
  · intro a j hja B hB_elem Y hY
    have hB := isHermitian_of_elem hB_elem
    rw [← iteratedDeriv_one, hnorm_iter Y B hY hB 1 0, iteratedDeriv_one]
    have hcd_f : ∀ q, ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η) :=
      fun q ↦ contDiff_smoothedEdgeCount_add_smul hY hB (E₁ q) (E₂ q) hη
    have hf_d : HasDerivAt
        (fun t : ℝ ↦ fun q : Fin k ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η)
        (fun q : Fin k ↦
          deriv (fun t : ℝ ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η) 0) 0 := by
      rw [hasDerivAt_pi]; exact fun q ↦ ((hcd_f q).differentiable (by simp) 0).hasDerivAt
    have hcomp := (((contDiff_edgeProductTestPartial k r).differentiable
      (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hf_d
    change |deriv (edgeProductTestPartial k r ∘
      fun t : ℝ ↦ fun q : Fin k ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η) 0| ≤ _
    rw [hcomp.deriv, ← Real.norm_eq_abs]
    have hfd_bd : ‖fderiv ℝ (edgeProductTestPartial k r)
        (fun q ↦ smoothedEdgeCount Y (E₁ q) (E₂ q) η)‖ ≤ C0 := by
      have h1 := norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (i := 1) (by omega) r
        (fun q ↦ smoothedEdgeCount Y (E₁ q) (E₂ q) η)
      simpa [norm_iteratedFDeriv_one] using h1
    have hq_bd (q : Fin k) :
        |deriv (fun t : ℝ ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η) 0| ≤
          4 * ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖) := by
      rw [← iteratedDeriv_one,
        iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow hY hB (E₁ q) (E₂ q) hη le_rfl 0, abs_mul]
      simp only [zero_smul, add_zero, pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
        mul_one]
      have hinv : |(-1 : ℝ) / Real.pi| ≤ 1 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]; linarith
      have htr (w : ℂ) (hw : w ∈ pts) : ‖((Y - w • 1)⁻¹ * B).trace‖ ≤
          2 * ∑ u ∈ pts, (‖(Y - u • 1)⁻¹ a j‖ + ‖(Y - u • 1)⁻¹ j a‖) := by
        have h1 : ‖((Y - w • 1)⁻¹ * B).trace‖ ≤
            2 * (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖) := by
          have ha0 : 0 ≤ ‖(Y - w • 1)⁻¹ a j‖ := norm_nonneg _
          have hj0 : 0 ≤ ‖(Y - w • 1)⁻¹ j a‖ := norm_nonneg _
          rcases hB_elem with rfl | rfl
          · rw [trace_mul_symmElementary_of_ne _ hja.symm]
            exact (norm_add_le _ _).trans (by linarith)
          · rw [trace_mul_skewHermitianElementary_of_ne _ hja.symm, norm_mul, Complex.norm_I,
              one_mul]
            exact (norm_sub_le _ _).trans (by linarith)
        have h2 : ‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖ ≤
            ∑ u ∈ pts, (‖(Y - u • 1)⁻¹ a j‖ + ‖(Y - u • 1)⁻¹ j a‖) :=
          Finset.single_le_sum (f := fun u ↦ ‖(Y - u • 1)⁻¹ a j‖ + ‖(Y - u • 1)⁻¹ j a‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hw
        linarith
      have him := (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans
        (add_le_add (htr _ (mem_edgePts_right E₁ E₂ η q)) (htr _ (mem_edgePts_left E₁ E₂ η q))))
      exact (mul_le_of_le_one_left (abs_nonneg _) hinv).trans (by linarith)
    have hpi_bd : ‖fun q : Fin k ↦
        deriv (fun t : ℝ ↦ smoothedEdgeCount (Y + t • B) (E₁ q) (E₂ q) η) 0‖ ≤
        4 * ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖) := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      intro q; rw [Real.norm_eq_abs]; exact hq_bd q
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.pos r
    have hstep := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (by simpa only [zero_smul, add_zero] using hfd_bd) hpi_bd (norm_nonneg _) hC0_nn)
    have hsum_nn : 0 ≤ ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    simp only [zero_smul, add_zero]
    refine hstep.trans ?_
    calc C0 * (4 * ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖))
        = 4 * 1 * C0 * ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖) := by ring
      _ ≤ 4 * (k : ℝ) * C0 * ∑ w ∈ pts, (‖(Y - w • 1)⁻¹ a j‖ + ‖(Y - w • 1)⁻¹ j a‖) := by gcongr
  · intro a j hja B hB_elem δ_G hδ0 hδ1 Y hY hYgood
    have hB := isHermitian_of_elem hB_elem
    rw [hnorm_iter Y B hY hB 2 0]
    let D : ℝ := Real.sqrt (20 * δ_G)
    have hD_sq : D ^ 2 = 20 * δ_G := Real.sq_sqrt (by positivity)
    have h1 := abs_iteratedDeriv_comp_pi_le (n := 2) (D := D) (contDiff_edgeProductTestPartial k r)
      (fun q ↦ by
        simpa only [Complex.coe_smul] using
          contDiff_smoothedEdgeCount_add_smul hY hB (E₁ q) (E₂ q) hη) 0 (Real.sqrt_nonneg _)
      (fun i hi ↦ norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (by omega) r _)
      fun q i hi1 hi2 ↦ by
        rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow hY hB (E₁ q) (E₂ q) hη hi1 0, abs_mul]
        simp only [zero_smul, add_zero]
        have hcf : |(-1 : ℝ) ^ i * ((i - 1).factorial : ℝ) / Real.pi| ≤ 1 := by
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
          have : ((i - 1).factorial : ℝ) ≤ 1 := by interval_cases i <;> norm_num
          linarith
        have hgood := (mem_edgeResolventGood_of_isHermitian hY).mp hYgood
        obtain ⟨hd1, ho1⟩ := hgood _ (mem_edgePts_left E₁ E₂ η q)
        obtain ⟨hd2, ho2⟩ := hgood _ (mem_edgePts_right E₁ E₂ η q)
        interval_cases i
        · have b1 := abs_im_trace_mul_elem_le_of_edgeResolventGood hja.symm hB_elem
            (ho1 a j hja.symm) (ho1 j a hja)
          have b2 := abs_im_trace_mul_elem_le_of_edgeResolventGood hja.symm hB_elem
            (ho2 a j hja.symm) (ho2 j a hja)
          have him : |((((Y - ((E₂ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ 1).trace -
              (((Y - ((E₁ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ 1).trace).im| ≤ 4 * δ_G := by
            simp only [pow_one, Complex.sub_im]; exact (abs_sub _ _).trans (by linarith)
          have h4D : 4 * δ_G ≤ D := by
            have hsq : (4 * δ_G) ^ 2 ≤ D ^ 2 := by rw [hD_sq]; nlinarith
            exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
          exact (mul_le_of_le_one_left (abs_nonneg _) hcf).trans (him.trans (by simpa using h4D))
        · have b1 := abs_im_trace_mul_elem_sq_le_of_edgeResolventGood hja.symm hB_elem hδ0.le hδ1
            (hd1 a) (hd1 j) (ho1 a j hja.symm) (ho1 j a hja)
          have b2 := abs_im_trace_mul_elem_sq_le_of_edgeResolventGood hja.symm hB_elem hδ0.le hδ1
            (hd2 a) (hd2 j) (ho2 a j hja.symm) (ho2 j a hja)
          have him : |((((Y - ((E₂ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ 2).trace -
              (((Y - ((E₁ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ 2).trace).im| ≤ 20 * δ_G := by
            rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith)
          exact (mul_le_of_le_one_left (abs_nonneg _) hcf).trans (him.trans hD_sq.ge)
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2, hD_sq] at h1; dsimp only [C2]; linarith
  · intro a δ_G hδ0 hδ1 Y hY hYgood
    have hB : (Matrix.symmElementary a a : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
      Matrix.isHermitian_symmElementary a a
    rw [← iteratedDeriv_one, hnorm_iter Y _ hY hB 1 0]
    have h1 := abs_iteratedDeriv_comp_pi_le (n := 1) (D := 40 * δ_G)
      (contDiff_edgeProductTestPartial k r)
      (fun q ↦ by
        simpa only [Complex.coe_smul] using
          contDiff_smoothedEdgeCount_add_smul hY hB (E₁ q) (E₂ q) hη) 0 (by positivity)
      (fun i hi ↦ norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (by omega) r _)
      fun q i hi1 hi2 ↦ by
        have rfl_i : i = 1 := by omega
        subst rfl_i
        rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow hY hB (E₁ q) (E₂ q) hη le_rfl 0,
          abs_mul]
        simp only [zero_smul, add_zero, pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
          mul_one]
        have hcf : |(-1 : ℝ) / Real.pi| ≤ 1 := by
          rw [abs_div, abs_neg, abs_one, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]; linarith
        have hgood := (mem_edgeResolventGood_of_isHermitian hY).mp hYgood
        have b1 := abs_im_trace_mul_symmElementary_self_pow_le_of_edgeResolventGood a le_rfl
          (by omega) hδ0.le hδ1 ((hgood _ (mem_edgePts_left E₁ E₂ η q)).1 a)
        have b2 := abs_im_trace_mul_symmElementary_self_pow_le_of_edgeResolventGood a le_rfl
          (by omega) hδ0.le hδ1 ((hgood _ (mem_edgePts_right E₁ E₂ η q)).1 a)
        simp only [pow_one] at b1 b2
        have him : |(((Y - ((E₂ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ *
              Matrix.symmElementary a a).trace -
            ((Y - ((E₁ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ *
              Matrix.symmElementary a a).trace).im| ≤ 40 * δ_G := by
          rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith)
        exact (mul_le_of_le_one_left (abs_nonneg _) hcf).trans him
    simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, C2, C0] using
      h1.trans_eq (by ring)
  · intro a j B hB_elem Y t hG8 m hm1 hm3
    have hB := isHermitian_of_elem hB_elem
    rw [hnorm_iter _ B (isHermitian_hermPart Y) hB m t]
    have h1 := abs_iteratedDeriv_comp_pi_le (n := m) (D := 256)
      (contDiff_edgeProductTestPartial k r)
      (fun q ↦ by
        simpa only [Complex.coe_smul] using
          contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart Y) hB (E₁ q) (E₂ q) hη)
      t (by norm_num)
      (fun i hi ↦ norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (hi.trans hm3) r _)
      fun q i hi1 him ↦ by
        have hb := abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound (isHermitian_hermPart Y)
          hB hB_elem (E₁ q) (E₂ q) hη (by norm_num) hi1 t (hG8 _ (mem_edgePts_left E₁ E₂ η q))
          (hG8 _ (mem_edgePts_right E₁ E₂ η q))
        have hnum : ((i - 1).factorial : ℝ) * 2 ^ (i + 1) * 8 ^ i ≤ 256 ^ i := by
          have hi3 : i ≤ 3 := him.trans hm3; interval_cases i <;> norm_num
        exact hb.trans hnum
    have hfac : (m.factorial : ℝ) ≤ 6 := by interval_cases m <;> norm_num
    have hpow : (256 : ℝ) ^ m ≤ 256 ^ 3 := pow_le_pow_right₀ (by norm_num) hm3
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0_nn) hpow (by positivity)
      (by positivity))
  · intro a j B hB_elem Y t m hm1 hm3
    have hB := isHermitian_of_elem hB_elem
    have hYt : (hermPart Y + t • B).IsHermitian :=
      (isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint]))
    rw [hnorm_iter _ B (isHermitian_hermPart Y) hB m t]
    have h1 := abs_iteratedDeriv_comp_pi_le (n := m) (D := 32 * η⁻¹)
      (contDiff_edgeProductTestPartial k r)
      (fun q ↦ by
        simpa only [Complex.coe_smul] using
          contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart Y) hB (E₁ q) (E₂ q) hη)
      t (by positivity)
      (fun i hi ↦ norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (hi.trans hm3) r _)
      fun q i hi1 him ↦ by
        have hz1 : 0 < ((E₁ q : ℂ) + Complex.I * (η : ℂ)).im := by simpa using hη
        have hz2 : 0 < ((E₂ q : ℂ) + Complex.I * (η : ℂ)).im := by simpa using hη
        have hG1 : ∀ u v, ‖(hermPart Y + t • B - ((E₁ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤
            η⁻¹ := fun u v ↦ by simpa using norm_resolvent_apply_le_inv_im hYt hz1 u v
        have hG2 : ∀ u v, ‖(hermPart Y + t • B - ((E₂ q : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤
            η⁻¹ := fun u v ↦ by simpa using norm_resolvent_apply_le_inv_im hYt hz2 u v
        have hb := abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound (isHermitian_hermPart Y)
          hB hB_elem (E₁ q) (E₂ q) hη (inv_nonneg.mpr hη.le) hi1 t hG1 hG2
        have hnum : ((i - 1).factorial : ℝ) * 2 ^ (i + 1) ≤ 32 ^ i := by
          have hi3 : i ≤ 3 := him.trans hm3; interval_cases i <;> norm_num
        exact hb.trans (by
          calc _ ≤ 32 ^ i * η⁻¹ ^ i := mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = (32 * η⁻¹) ^ i := by rw [mul_pow])
    have hfac : (m.factorial : ℝ) ≤ 6 := by interval_cases m <;> norm_num
    have hpow : (32 * η⁻¹) ^ m ≤ 32 ^ 3 * η⁻¹ ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hm3)
        (pow_le_pow_right₀ hη_ge1 hm3) (by positivity) (by positivity)
    exact h1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0_nn) hpow (by positivity)
      (by positivity)).trans_eq (by dsimp only [C_gl]; ring)

end PartialCompBounds

end ProbabilityTheory
