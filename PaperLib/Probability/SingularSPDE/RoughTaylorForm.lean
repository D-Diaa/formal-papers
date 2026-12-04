module

public import PaperLib.Probability.SingularSPDE.RoughTaylorRem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Truncated Taylor-Form Approximation and Algebraic Defect Identities

Under standard Lean axioms, algebraic layer for the truncated Taylor-form approximation $A_{s, t}
\in
T^{(N)}(\mathbb{R}^{d + e})$ to the augmented smooth signature $S^{(N)}(x, y)_{s, t}$ in Lyons's
Universal Limit Theorem:

- Basis partial derivatives `partialDeriv`, multilinear coordinate expansions
  `multilinear_apply_const_eq_sum` and `inv_factorial_iteratedFDeriv_add_eq_sum`.
- General iterated simplex integrals `iterSimplexIntegral`, multilinearity, and exact Chen
  multiplication (`iterSimplexIntegral_chen`, `polySigIntegral_chen`).
- Truncated Taylor-form terms `taylorFormTerm` and tensor `taylorFormApprox`, diagonal level-$k$
  decoupling (`taylorFormTerm_diag_eq`), fixed-base Chen identity (`taylorFormTerm_chen`),
  exact defect decomposition (`taylorFormApprox_defect_eq`), and exact base-point shift
  representation via multivariate Taylor remainders (`taylorFormTerm_base_shift_eq`).

## Main declarations

- `ProbabilityTheory.basisVec`, `ProbabilityTheory.partialDeriv`,
  `ProbabilityTheory.exactMultiIndices`, `ProbabilityTheory.liftX`, `ProbabilityTheory.liftY`.
- `ProbabilityTheory.iterSimplexIntegral`, `ProbabilityTheory.iterSimplexIntegral_chen`,
  `ProbabilityTheory.polySigIntegral_chen`.
- `ProbabilityTheory.taylorFormTerm`, `ProbabilityTheory.taylorFormApprox`,
  `ProbabilityTheory.taylorFormTerm_diag_eq`, `ProbabilityTheory.taylorFormTerm_chen`,
  `ProbabilityTheory.taylorFormApprox_defect_eq`, `ProbabilityTheory.taylorFormTerm_base_shift_eq`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Coordinate basis vectors and partial derivatives -/

section PartialDerivs

/-- Standard basis vector $e_\tau \in \mathbb{R}^e$. -/
def basisVec {e : ℕ} (τ : Fin e) : Fin e → ℝ :=
  Pi.single τ (1 : ℝ)

lemma basisVec_def {e : ℕ} (τ : Fin e) :
    basisVec τ = Pi.single τ (1 : ℝ) := rfl

@[simp]
theorem norm_basisVec_le_one {e : ℕ} (τ : Fin e) : ‖basisVec τ‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  by_cases hj : j = τ
  · subst hj; simp [basisVec]
  · simp [basisVec, Pi.single_eq_of_ne hj]

/-- Basis expansion $h = \sum_\tau h_\tau e_\tau$ in $\mathbb{R}^e$. -/
theorem eq_sum_smul_basisVec {e : ℕ} (h : Fin e → ℝ) :
    h = ∑ τ : Fin e, h τ • basisVec τ := by
  funext j
  simp [Finset.sum_apply, basisVec, Pi.single_apply]

/-- Iterated coordinate partial derivative $\partial^{\sigma_0} \cdots \partial^{\sigma_{n-1}} g(v)$
defined as `iteratedFDeriv ℝ n g v` evaluated on basis vectors `basisVec (σ c)`. -/
noncomputable def partialDeriv {e : ℕ} (g : (Fin e → ℝ) → ℝ) (n : ℕ) (σ : Fin n → Fin e)
    (v : Fin e → ℝ) : ℝ :=
  iteratedFDeriv ℝ n g v (fun c ↦ basisVec (σ c))

lemma partialDeriv_def {e : ℕ} (g : (Fin e → ℝ) → ℝ) (n : ℕ) (σ : Fin n → Fin e)
    (v : Fin e → ℝ) :
    partialDeriv g n σ v = iteratedFDeriv ℝ n g v (fun c ↦ basisVec (σ c)) := rfl

@[simp]
theorem partialDeriv_zero {e : ℕ} (g : (Fin e → ℝ) → ℝ) (σ : Fin 0 → Fin e) (v : Fin e → ℝ) :
    partialDeriv g 0 σ v = g v := by
  simp [partialDeriv_def, iteratedFDeriv_zero_apply]

theorem isSmoothHolder_partialDeriv {e r n : ℕ} {α C : ℝ} {g : (Fin e → ℝ) → ℝ}
    (hg : IsSmoothHolder (r + n) α C g) (σ : Fin n → Fin e) :
    IsSmoothHolder r α C (partialDeriv g n σ) :=
  hg.eval_const (fun c ↦ basisVec (σ c)) (fun c ↦ norm_basisVec_le_one (σ c))

theorem abs_partialDeriv_le {e n : ℕ} {C : ℝ} {g : (Fin e → ℝ) → ℝ}
    (hC : 0 ≤ C) (hbd : ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ C) (σ : Fin n → Fin e)
    (v : Fin e → ℝ) :
    |partialDeriv g n σ v| ≤ C := by
  rw [partialDeriv_def, ← Real.norm_eq_abs]
  have hprod : ∏ c : Fin n, ‖basisVec (σ c)‖ ≤ 1 := by
    have hstep : ∀ s : Finset (Fin n), ∏ c ∈ s, ‖basisVec (σ c)‖ ≤ 1 := by
      intro s
      refine Finset.cons_induction (by simp) (fun a s' ha ih ↦ ?_) s
      rw [Finset.prod_cons]
      exact (mul_le_mul (norm_basisVec_le_one (σ a)) ih
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact hstep Finset.univ
  calc ‖iteratedFDeriv ℝ n g v (fun c ↦ basisVec (σ c))‖
      ≤ ‖iteratedFDeriv ℝ n g v‖ * ∏ c : Fin n, ‖basisVec (σ c)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ C * 1 := mul_le_mul (hbd v) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC
    _ = C := mul_one C

/-- Multilinear evaluation on a constant tuple `fun _ ↦ h` expanded in the standard basis. -/
theorem multilinear_apply_const_eq_sum {e n : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ Fin e → ℝ) ℝ) (h : Fin e → ℝ) :
    T (fun _ ↦ h) = ∑ σ : Fin n → Fin e, T (fun c ↦ basisVec (σ c)) * ∏ c : Fin n, h (σ c) := by
  have hfun : (fun _ : Fin n ↦ h) =
      fun _ : Fin n ↦ ∑ τ ∈ (Finset.univ : Finset (Fin e)), h τ • basisVec τ :=
    funext fun _ ↦ eq_sum_smul_basisVec h
  rw [hfun, MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (Fin e))) = Finset.univ := by
    ext σ; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply, smul_eq_mul, mul_comm]

theorem iteratedFDeriv_diag_eq_sum_partialDeriv {e n : ℕ} (g : (Fin e → ℝ) → ℝ)
    (v h : Fin e → ℝ) :
    iteratedFDeriv ℝ n g v (fun _ ↦ h) =
      ∑ σ : Fin n → Fin e, partialDeriv g n σ v * ∏ c : Fin n, h (σ c) :=
  multilinear_apply_const_eq_sum (iteratedFDeriv ℝ n g v).toMultilinearMap h

/-- Expanding the trailing `c` arguments of `iteratedFDeriv ℝ (b + c) g y` in the standard basis
expresses it via `iteratedFDeriv ℝ b (partialDeriv g c σ) y`. -/
theorem iteratedFDeriv_append_eq_sum_partialDeriv {e b c : ℕ} {g : (Fin e → ℝ) → ℝ}
    (hg : ContDiff ℝ (b + c) g) (y w v : Fin e → ℝ) :
    iteratedFDeriv ℝ (b + c) g y (Fin.append (fun _ : Fin b ↦ w) (fun _ : Fin c ↦ v)) =
      ∑ σ : Fin c → Fin e,
        iteratedFDeriv ℝ b (partialDeriv g c σ) y (fun _ ↦ w) * ∏ p : Fin c, v (σ p) := by
  let T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin c ↦ Fin e → ℝ) ℝ :=
    { toFun := fun s ↦ iteratedFDeriv ℝ (b + c) g y (Fin.append (fun _ : Fin b ↦ w) s)
      map_update_add' := fun s i x₁ x₂ ↦ by
        have hupd : ∀ u : Fin e → ℝ,
            Fin.append (fun _ : Fin b ↦ w) (Function.update s i u) =
              Function.update (Fin.append (fun _ : Fin b ↦ w) s) (Fin.natAdd b i) u := fun u ↦ by
          funext j
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
          · have hne : Fin.castAdd c j₁ ≠ Fin.natAdd b i := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [Fin.append_left, Function.update_of_ne hne]
          · by_cases hji : j₂ = i
            · subst hji; simp [Fin.append_right]
            · have hne : Fin.natAdd b j₂ ≠ Fin.natAdd b i := fun h ↦ by
                have hv : b + j₂.1 = b + i.1 := by
                  simpa only [Fin.val_natAdd] using congrArg Fin.val h
                exact hji (Fin.ext (by omega))
              simp [Fin.append_right, Function.update_of_ne hji, Function.update_of_ne hne]
        rw [hupd (x₁ + x₂), hupd x₁, hupd x₂, ContinuousMultilinearMap.map_update_add]
      map_update_smul' := fun s i r x ↦ by
        have hupd : ∀ u : Fin e → ℝ,
            Fin.append (fun _ : Fin b ↦ w) (Function.update s i u) =
              Function.update (Fin.append (fun _ : Fin b ↦ w) s) (Fin.natAdd b i) u := fun u ↦ by
          funext j
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
          · have hne : Fin.castAdd c j₁ ≠ Fin.natAdd b i := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [Fin.append_left, Function.update_of_ne hne]
          · by_cases hji : j₂ = i
            · subst hji; simp [Fin.append_right]
            · have hne : Fin.natAdd b j₂ ≠ Fin.natAdd b i := fun h ↦ by
                have hv : b + j₂.1 = b + i.1 := by
                  simpa only [Fin.val_natAdd] using congrArg Fin.val h
                exact hji (Fin.ext (by omega))
              simp [Fin.append_right, Function.update_of_ne hji, Function.update_of_ne hne]
        rw [hupd (r • x), hupd x, ContinuousMultilinearMap.map_update_smul, RingHom.id_apply] }
  have h1 := multilinear_apply_const_eq_sum T v
  refine h1.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
  congr 1
  exact (iteratedFDeriv_eval_const (fun p ↦ basisVec (σ p)) b hg y (fun _ ↦ w)).symm

/-- Binomial coordinate expansion of $\frac{1}{a!} D^a g(y)[(w + v)^{\otimes a}]$ separating the
fixed increment $w$ into derivatives of `partialDeriv g c σ` and the variable increment $v$ into
monomials $\prod_{p < c} v_{\sigma(p)}$. -/
theorem inv_factorial_iteratedFDeriv_add_eq_sum {e a : ℕ} {g : (Fin e → ℝ) → ℝ}
    (hg : ContDiff ℝ a g) (y w v : Fin e → ℝ) :
    ((a ! : ℝ)⁻¹) * iteratedFDeriv ℝ a g y (fun _ ↦ w + v) =
      ∑ c ∈ Finset.range (a + 1),
        ∑ σ : Fin c → Fin e,
          ((((a - c) ! : ℝ)⁻¹ * iteratedFDeriv ℝ (a - c) (partialDeriv g c σ) y (fun _ ↦ w)) *
            ((c ! : ℝ)⁻¹ * ∏ p : Fin c, v (σ p))) := by
  rw [iteratedFDeriv_add_self_eq_sum a hg y w v]
  rw [← Finset.sum_range_reflect (fun b ↦ ((b ! : ℝ)⁻¹ * ((a - b) ! : ℝ)⁻¹) *
    iteratedFDeriv ℝ a g y (fun i : Fin a ↦ if i.1 < b then w else v)) (a + 1)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hca : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hsub : a + 1 - 1 - c = a - c := by omega
  have hsub2 : a - (a - c) = c := Nat.sub_sub_self hca
  rw [hsub, hsub2]
  have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u₁ : Fin n₁ → Fin e → ℝ) (u₂ : Fin n₂ → Fin e → ℝ),
      (∀ i : Fin n₁, u₁ i = u₂ ⟨i.1, h ▸ i.2⟩) →
      iteratedFDeriv ℝ n₁ g y u₁ = iteratedFDeriv ℝ n₂ g y u₂ := by
    rintro n₁ _ rfl u₁ u₂ h; congr 1; exact funext h
  have hbc : a = (a - c) + c := (Nat.sub_add_cancel hca).symm
  have happ : iteratedFDeriv ℝ a g y (fun i : Fin a ↦ if i.1 < a - c then w else v) =
      iteratedFDeriv ℝ ((a - c) + c) g y
        (Fin.append (fun _ : Fin (a - c) ↦ w) (fun _ : Fin c ↦ v)) := by
    refine hcast a ((a - c) + c) hbc _ _ fun i ↦ ?_
    by_cases hi : i.1 < a - c
    · simp only [hi, ↓reduceIte]
      have harg : (⟨i.1, hbc ▸ i.2⟩ : Fin ((a - c) + c)) = Fin.castAdd c ⟨i.1, hi⟩ :=
        Fin.ext rfl
      rw [harg, Fin.append_left]
    · simp only [hi, ↓reduceIte]
      have harg : (⟨i.1, hbc ▸ i.2⟩ : Fin ((a - c) + c)) =
          Fin.natAdd (a - c) ⟨i.1 - (a - c), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [harg, Fin.append_right]
  have hg' : ContDiff ℝ (((a - c) + c : ℕ)) g := by rw [← hbc]; exact hg
  rw [happ, iteratedFDeriv_append_eq_sum_partialDeriv hg' y w v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

end PartialDerivs

/-! ### Exact multi-indices and augmented coordinate lifts -/

section MultiIndicesAndLifts

/-- Multi-indices $a : \mathrm{Fin}\,k \to \mathbb{N}$ with exact total degree $\sum_i a_i = r$. -/
def exactMultiIndices (k r : ℕ) : Finset (Fin k → ℕ) :=
  (boundedMultiIndices k r).filter fun a ↦ ∑ i : Fin k, a i = r

@[simp]
theorem mem_exactMultiIndices {k r : ℕ} {a : Fin k → ℕ} :
    a ∈ exactMultiIndices k r ↔ ∑ i : Fin k, a i = r := by
  simp only [exactMultiIndices, Finset.mem_filter, mem_boundedMultiIndices, and_iff_right_iff_imp]
  intro h; omega

theorem exactMultiIndices_zero_zero :
    exactMultiIndices 0 0 = {Fin.elim0} := by
  ext a; simp [Subsingleton.elim a Fin.elim0]

theorem exactMultiIndices_zero_succ (r : ℕ) :
    exactMultiIndices 0 (r + 1) = ∅ := by
  ext a; simp

theorem exactMultiIndices_deg_zero (k : ℕ) :
    exactMultiIndices k 0 = {fun _ ↦ 0} := by
  ext a
  simp only [mem_exactMultiIndices, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    exact this
  · intro h; subst h; simp

/-- Coordinate embedding $\mathrm{Fin}\,d \hookrightarrow \mathrm{Fin}(d + e)$ for the driver. -/
def liftX {d e : ℕ} (β : Fin d) : Fin (d + e) :=
  ⟨β.1, by omega⟩

/-- Coordinate embedding $\mathrm{Fin}\,e \hookrightarrow \mathrm{Fin}(d + e)$ for the state. -/
def liftY {d e : ℕ} (τ : Fin e) : Fin (d + e) :=
  ⟨d + τ.1, by omega⟩

@[simp]
theorem augPath_liftX {d e : ℕ} (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (t : ℝ) (β : Fin d) :
    augPath x y t (liftX β) = x t β := by
  rw [augPath_apply_lt x y t (by simp [liftX, β.2])]
  rfl

@[simp]
theorem augPath_liftY {d e : ℕ} (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (t : ℝ) (τ : Fin e) :
    augPath x y t (liftY τ) = y t τ := by
  have hnot : ¬ (liftY (d := d) τ).1 < d := by simp [liftY]
  rw [augPath_apply_ge x y t hnot]
  congr 1; exact Fin.ext (by simp [liftY])

theorem deriv_augPath_liftX {d e : ℕ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (t : ℝ) (β : Fin d) :
    deriv (augPath x y) t (liftX β) = deriv x t β := by
  have hda : DifferentiableAt ℝ (augPath x y) t :=
    (contDiff_augPath hx hy).differentiable (by simp) t
  have hdx : DifferentiableAt ℝ x t := hx.differentiable (by simp) t
  let pA : (Fin (d + e) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (liftX β)
  let pX : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) β
  have h1 : deriv (augPath x y) t (liftX β) = deriv (fun s ↦ augPath x y s (liftX β)) t :=
    (pA.hasFDerivAt.comp_hasDerivAt t hda.hasDerivAt).deriv.symm
  have h2 : deriv (fun s ↦ x s β) t = deriv x t β :=
    (pX.hasFDerivAt.comp_hasDerivAt t hdx.hasDerivAt).deriv
  rw [h1, show (fun s ↦ augPath x y s (liftX β)) = fun s ↦ x s β from
    funext fun s ↦ augPath_liftX x y s β, h2]

theorem smoothSignatureLevel_augPath_liftX {d e : ℕ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) :
    ∀ (k : ℕ) (β : Fin k → Fin d) (s t : ℝ),
      smoothSignatureLevel (augPath x y) k s t (fun i ↦ liftX (β i)) =
        smoothSignatureLevel x k s t β
  | 0, _, _, _ => rfl
  | k + 1, β, s, t => by
      rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [smoothSignatureLevel_augPath_liftX hx hy k (fun i ↦ β i.castSucc) s r,
        deriv_augPath_liftX hx hy r (β (Fin.last k))]

end MultiIndicesAndLifts

/-! ### Iterated simplex integrals and Chen multiplication -/

section IterSimplexIntegral

/-- General $m$-fold iterated simplex integral
$\int_{s < r_0 < \dots < r_{m-1} < t} \prod_{i=0}^{m-1} f_i(r_i)\,\mathrm{d}r$. -/
noncomputable def iterSimplexIntegral : (m : ℕ) → (Fin m → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | m + 1, f, s, t =>
      ∫ r in s..t, iterSimplexIntegral m (fun i ↦ f i.castSucc) s r * f (Fin.last m) r

@[simp]
theorem iterSimplexIntegral_zero (f : Fin 0 → ℝ → ℝ) (s t : ℝ) :
    iterSimplexIntegral 0 f s t = 1 := rfl

theorem iterSimplexIntegral_succ (m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) (s t : ℝ) :
    iterSimplexIntegral (m + 1) f s t =
      ∫ r in s..t, iterSimplexIntegral m (fun i ↦ f i.castSucc) s r * f (Fin.last m) r := rfl

theorem continuous_iterSimplexIntegral :
    ∀ (m : ℕ) (f : Fin m → ℝ → ℝ), (∀ i, Continuous (f i)) → ∀ s : ℝ,
      Continuous (fun t ↦ iterSimplexIntegral m f s t)
  | 0, _, _, _ => continuous_const
  | m + 1, f, hf, s =>
      intervalIntegral.continuous_primitive
        (fun a b ↦ ((continuous_iterSimplexIntegral m (fun i ↦ f i.castSucc)
          (fun i ↦ hf i.castSucc) s).mul (hf (Fin.last m))).intervalIntegrable a b) s

theorem iterSimplexIntegral_congr_fun :
    ∀ {m : ℕ} {f g : Fin m → ℝ → ℝ}, (∀ i r, f i r = g i r) → ∀ s t : ℝ,
      iterSimplexIntegral m f s t = iterSimplexIntegral m g s t
  | 0, _, _, _, _, _ => rfl
  | m + 1, _, _, hfg, s, t => by
      rw [iterSimplexIntegral_succ, iterSimplexIntegral_succ]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [iterSimplexIntegral_congr_fun (fun i r' ↦ hfg i.castSucc r') s r, hfg (Fin.last m) r]

theorem iterSimplexIntegral_mul_const :
    ∀ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ) (s t : ℝ),
      iterSimplexIntegral m (fun i r ↦ c i * f i r) s t =
        (∏ i : Fin m, c i) * iterSimplexIntegral m f s t
  | 0, _, _, _, _ => by simp
  | m + 1, c, f, s, t => by
      rw [iterSimplexIntegral_succ, iterSimplexIntegral_succ, Fin.prod_univ_castSucc]
      have hint : ∀ r,
          iterSimplexIntegral m (fun i r' ↦ c i.castSucc * f i.castSucc r') s r *
            (c (Fin.last m) * f (Fin.last m) r) =
          ((∏ i : Fin m, c i.castSucc) * c (Fin.last m)) *
            (iterSimplexIntegral m (fun i ↦ f i.castSucc) s r * f (Fin.last m) r) := fun r ↦ by
        rw [iterSimplexIntegral_mul_const m (fun i ↦ c i.castSucc) (fun i ↦ f i.castSucc) s r]
        ring
      simp_rw [hint]
      rw [intervalIntegral.integral_const_mul]

/-- Multilinearity of `iterSimplexIntegral` over finite sums in each factor. -/
theorem iterSimplexIntegral_sum_finset {ι : Type*} :
    ∀ (m : ℕ) (S : Fin m → Finset ι) (h : Fin m → ι → ℝ → ℝ),
      (∀ i j, Continuous (h i j)) → ∀ s t : ℝ,
      iterSimplexIntegral m (fun i r ↦ ∑ j ∈ S i, h i j r) s t =
        ∑ g ∈ Fintype.piFinset S, iterSimplexIntegral m (fun i r ↦ h i (g i) r) s t
  | 0, S, _, _, s, t => by
      have hpi : Fintype.piFinset S = {Fin.elim0} := by
        ext g
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim g Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
      rw [hpi, Finset.sum_singleton, iterSimplexIntegral_zero, iterSimplexIntegral_zero]
  | m + 1, S, h, hh, s, t => by
      rw [iterSimplexIntegral_succ]
      have hih : ∀ r,
          iterSimplexIntegral m (fun i r' ↦ ∑ j ∈ S i.castSucc, h i.castSucc j r') s r =
            ∑ ψ ∈ Fintype.piFinset (fun i : Fin m ↦ S i.castSucc),
              iterSimplexIntegral m (fun i r' ↦ h i.castSucc (ψ i) r') s r := fun r ↦
        iterSimplexIntegral_sum_finset m (fun i ↦ S i.castSucc) (fun i ↦ h i.castSucc)
          (fun i j ↦ hh i.castSucc j) s r
      simp_rw [hih, Finset.sum_mul, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum]
      · have hinner : ∀ ψ ∈ Fintype.piFinset (fun i : Fin m ↦ S i.castSucc),
            (∫ r in s..t, ∑ j ∈ S (Fin.last m),
              iterSimplexIntegral m (fun i r' ↦ h i.castSucc (ψ i) r') s r *
                h (Fin.last m) j r) =
            ∑ j ∈ S (Fin.last m), ∫ r in s..t,
              iterSimplexIntegral m (fun i r' ↦ h i.castSucc (ψ i) r') s r *
                h (Fin.last m) j r := fun ψ _ ↦
          intervalIntegral.integral_finsetSum fun j _ ↦
            ((continuous_iterSimplexIntegral m _ (fun i ↦ hh i.castSucc (ψ i)) s).mul
              (hh (Fin.last m) j)).intervalIntegrable s t
        rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.1 p.2) (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ heq ↦ ?_) (fun g hg ↦ ?_) (fun p _ ↦ ?_)
        · simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
          intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simpa using hp.2
          · simpa using hp.1 i'
        · have h1 : p₁.1 = p₂.1 := funext fun i ↦ by
            have := congrFun heq i.castSucc; simpa using this
          have h2 : p₁.2 = p₂.2 := by
            have := congrFun heq (Fin.last m); simpa using this
          exact Sigma.ext h1 (by rw [h2])
        · refine ⟨⟨fun i ↦ g i.castSucc, g (Fin.last m)⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hg ⊢
            exact ⟨fun i ↦ hg i.castSucc, hg (Fin.last m)⟩
          · funext i; refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
        · rw [iterSimplexIntegral_succ]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          congr 1
          · exact iterSimplexIntegral_congr_fun (fun i r' ↦ by simp) s r
          · simp
      · intro ψ _
        exact (continuous_finsetSum _ fun j _ ↦
          (continuous_iterSimplexIntegral m _ (fun i ↦ hh i.castSucc (ψ i)) s).mul
            (hh (Fin.last m) j)).intervalIntegrable s t

/-- Multilinearity of `iterSimplexIntegral` over dependent `Fintype` sums in each factor. -/
theorem iterSimplexIntegral_sum_univ :
    ∀ (m : ℕ) {ι : Fin m → Type*} [∀ i, Fintype (ι i)]
      (h : (i : Fin m) → ι i → ℝ → ℝ), (∀ i j, Continuous (h i j)) → ∀ s t : ℝ,
      iterSimplexIntegral m (fun i r ↦ ∑ j : ι i, h i j r) s t =
        ∑ g : (i : Fin m) → ι i, iterSimplexIntegral m (fun i r ↦ h i (g i) r) s t
  | 0, ι, _, _, _, s, t => by
      have huniv : (Finset.univ : Finset ((i : Fin 0) → ι i)) = {fun i ↦ Fin.elim0 i} := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton, iterSimplexIntegral_zero, iterSimplexIntegral_zero]
  | m + 1, ι, _, h, hh, s, t => by
      rw [iterSimplexIntegral_succ]
      have hih : ∀ r,
          iterSimplexIntegral m (fun i r' ↦ ∑ j : ι i.castSucc, h i.castSucc j r') s r =
            ∑ ψ : (i : Fin m) → ι i.castSucc,
              iterSimplexIntegral m (fun i r' ↦ h i.castSucc (ψ i) r') s r := fun r ↦
        iterSimplexIntegral_sum_univ m (fun i ↦ h i.castSucc) (fun i j ↦ hh i.castSucc j) s r
      simp_rw [hih, Finset.sum_mul, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum]
      · have hinner : ∀ ψ : (i : Fin m) → ι i.castSucc,
            (∫ r in s..t, ∑ j : ι (Fin.last m),
              iterSimplexIntegral m (fun i r' ↦ h i.castSucc (ψ i) r') s r *
                h (Fin.last m) j r) =
            ∑ j : ι (Fin.last m), ∫ r in s..t,
              iterSimplexIntegral m (fun i r' ↦ h i.castSucc (ψ i) r') s r *
                h (Fin.last m) j r := fun ψ ↦
          intervalIntegral.integral_finsetSum fun j _ ↦
            ((continuous_iterSimplexIntegral m _ (fun i ↦ hh i.castSucc (ψ i)) s).mul
              (hh (Fin.last m) j)).intervalIntegrable s t
        rw [Finset.sum_congr rfl fun ψ _ ↦ hinner ψ, ← Fintype.sum_prod_type']
        let e : (((i : Fin m) → ι i.castSucc) × ι (Fin.last m)) ≃
            ((i : Fin (m + 1)) → ι i) :=
          { toFun := fun p ↦ Fin.snoc p.1 p.2
            invFun := fun g ↦ (fun i ↦ g i.castSucc, g (Fin.last m))
            left_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
            right_inv := fun g ↦ funext fun i ↦
              Fin.lastCases (by simp) (fun i' ↦ by simp) i }
        refine Fintype.sum_equiv e _ _ fun p ↦ ?_
        rw [iterSimplexIntegral_succ]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        congr 1
        · exact iterSimplexIntegral_congr_fun
            (fun i r' ↦ by dsimp only [e, Equiv.coe_fn_mk]; simp) s r
        · dsimp only [e, Equiv.coe_fn_mk]; simp
      · intro ψ _
        exact (continuous_finsetSum _ fun j _ ↦
          (continuous_iterSimplexIntegral m _ (fun i ↦ hh i.castSucc (ψ i)) s).mul
            (hh (Fin.last m) j)).intervalIntegrable s t

/-- **Exact Chen multiplication identity** for `iterSimplexIntegral`. -/
theorem iterSimplexIntegral_chen :
    ∀ (m : ℕ) (f : Fin m → ℝ → ℝ), (∀ i, Continuous (f i)) → ∀ (s u t : ℝ),
      iterSimplexIntegral m f s t =
        ∑ j : Fin (m + 1),
          iterSimplexIntegral j.1 (fun i ↦ f ⟨i.1, by omega⟩) s u *
          iterSimplexIntegral (m - j.1) (fun i ↦ f ⟨j.1 + i.1, by omega⟩) u t
  | 0, _, _, _, _, _ => by simp
  | m + 1, f, hf, s, u, t => by
      rw [iterSimplexIntegral_succ]
      have hcont : Continuous (fun r ↦
          iterSimplexIntegral m (fun i ↦ f i.castSucc) s r * f (Fin.last m) r) :=
        (continuous_iterSimplexIntegral m (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc) s).mul
          (hf (Fin.last m))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable s u) (hcont.intervalIntegrable u t)]
      have hih : ∀ r,
          iterSimplexIntegral m (fun i ↦ f i.castSucc) s r * f (Fin.last m) r =
            ∑ j : Fin (m + 1),
              iterSimplexIntegral j.1 (fun i ↦ f ⟨i.1, by omega⟩) s u *
              (iterSimplexIntegral (m - j.1) (fun i ↦ f ⟨j.1 + i.1, by omega⟩) u r *
                f (Fin.last m) r) := fun r ↦ by
        rw [iterSimplexIntegral_chen m (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc) s u r,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc]
        rfl
      have hright :
          (∫ r in u..t, iterSimplexIntegral m (fun i ↦ f i.castSucc) s r * f (Fin.last m) r) =
            ∑ j : Fin (m + 1),
              iterSimplexIntegral j.1 (fun i ↦ f ⟨i.1, by omega⟩) s u *
              iterSimplexIntegral (m + 1 - j.1) (fun i ↦ f ⟨j.1 + i.1, by omega⟩) u t := by
        simp_rw [hih]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have hstep : m + 1 - j.1 = (m - j.1) + 1 := by omega
          have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (g₁ : Fin n₁ → ℝ → ℝ) (g₂ : Fin n₂ → ℝ → ℝ),
              (∀ i r, g₁ i r = g₂ ⟨i.1, h ▸ i.2⟩ r) →
              iterSimplexIntegral n₁ g₁ u t = iterSimplexIntegral n₂ g₂ u t := by
            rintro n₁ _ rfl g₁ g₂ h; exact iterSimplexIntegral_congr_fun h u t
          rw [hcast (m + 1 - j.1) ((m - j.1) + 1) hstep _
            (fun i ↦ f ⟨j.1 + i.1, by omega⟩) (fun _ _ ↦ rfl), iterSimplexIntegral_succ]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          congr 2
          exact Fin.ext (by simp; omega)
        · intro j _
          exact (continuous_const.mul ((continuous_iterSimplexIntegral (m - j.1) _
            (fun i ↦ hf _) u).mul (hf (Fin.last m)))).intervalIntegrable u t
      rw [hright, add_comm]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1
      · have hzero : ∀ (n : ℕ) (hn : n = 0) (g : Fin n → ℝ → ℝ),
            iterSimplexIntegral n g u t = 1 := by
          rintro _ rfl _; rfl
        rw [hzero _ (by simp), mul_one, ← iterSimplexIntegral_succ]
        exact iterSimplexIntegral_congr_fun (fun _ _ ↦ rfl) s u

/-- Relation between `polySigIntegral` and `iterSimplexIntegral`. -/
theorem polySigIntegral_eq_iterSimplexIntegral {m : ℕ} (z : ℝ → Fin m → ℝ) (base : ℝ) :
    ∀ (k : ℕ) (deg : Fin k → ℕ) (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m)
      (s t : ℝ),
      polySigIntegral z base k deg σ β s t =
        iterSimplexIntegral k
          (fun i r ↦ (∏ a : Fin (deg i), (z r (σ i a) - z base (σ i a))) * deriv z r (β i)) s t
  | 0, _, _, _, _, _ => rfl
  | k + 1, deg, σ, β, s, t => by
      rw [polySigIntegral_succ, iterSimplexIntegral_succ]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [polySigIntegral_eq_iterSimplexIntegral z base k (fun i ↦ deg i.castSucc)
        (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc) s r, mul_assoc]

/-- **Chen multiplication identity for `polySigIntegral`** at a fixed base point `base`. -/
theorem polySigIntegral_chen {m : ℕ} {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z) (base : ℝ)
    (k : ℕ) (deg : Fin k → ℕ) (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m)
    (s u t : ℝ) :
    polySigIntegral z base k deg σ β s t =
      ∑ j : Fin (k + 1),
        polySigIntegral z base j.1 (fun i ↦ deg ⟨i.1, by omega⟩)
          (fun i ↦ σ ⟨i.1, by omega⟩) (fun i ↦ β ⟨i.1, by omega⟩) s u *
        polySigIntegral z base (k - j.1) (fun i ↦ deg ⟨j.1 + i.1, by omega⟩)
          (fun i ↦ σ ⟨j.1 + i.1, by omega⟩) (fun i ↦ β ⟨j.1 + i.1, by omega⟩) u t := by
  have hcont : ∀ i : Fin k, Continuous (fun r ↦
      (∏ a : Fin (deg i), (z r (σ i a) - z base (σ i a))) * deriv z r (β i)) := fun i ↦
    (continuous_finsetProd _ fun a _ ↦
      ((continuous_apply (σ i a)).comp hz.continuous).sub continuous_const).mul
      ((continuous_apply (β i)).comp (hz.continuous_deriv le_rfl))
  rw [polySigIntegral_eq_iterSimplexIntegral, iterSimplexIntegral_chen k _ hcont s u t]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polySigIntegral_eq_iterSimplexIntegral, polySigIntegral_eq_iterSimplexIntegral]

end IterSimplexIntegral

/-! ### Truncated Taylor-form terms and tensor approximation -/

section TaylorForm

variable {d e : ℕ}

/-- Single $(k, L)$-graded Taylor-form term $B(V, x, y; \mathrm{base}; a_1, a_2)^{(k, L)}(w)$
anchored at `base` over the time interval $[a_1, a_2]$. -/
noncomputable def taylorFormTerm
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ)
    (base a₁ a₂ : ℝ) (k L : ℕ) (w : Fin k → Fin (d + e)) : ℝ :=
  if k ≤ L then
    ∑ β : Fin k → Fin d,
      ∑ a ∈ exactMultiIndices k (L - k),
        ∑ σ : (i : Fin k) → Fin (a i) → Fin e,
          (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
          polySigIntegral (augPath x y) base k a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) a₁ a₂
  else 0

lemma taylorFormTerm_def (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (base a₁ a₂ : ℝ) (k L : ℕ)
    (w : Fin k → Fin (d + e)) :
    taylorFormTerm V x y base a₁ a₂ k L w =
      if k ≤ L then
        ∑ β : Fin k → Fin d,
          ∑ a ∈ exactMultiIndices k (L - k),
            ∑ σ : (i : Fin k) → Fin (a i) → Fin e,
              (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
                partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
              polySigIntegral (augPath x y) base k a
                (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) a₁ a₂
      else 0 := rfl

@[simp]
theorem taylorFormTerm_of_lt (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (base a₁ a₂ : ℝ) {k L : ℕ} (h : L < k)
    (w : Fin k → Fin (d + e)) :
    taylorFormTerm V x y base a₁ a₂ k L w = 0 := by
  simp [taylorFormTerm_def, Nat.not_le.mpr h]

@[simp]
theorem taylorFormTerm_zero_zero (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (base a₁ a₂ : ℝ) (w : Fin 0 → Fin (d + e)) :
    taylorFormTerm V x y base a₁ a₂ 0 0 w = 1 := by
  simp only [taylorFormTerm_def, le_rfl, ↓reduceIte, Nat.sub_self, exactMultiIndices_zero_zero]
  simp

@[simp]
theorem taylorFormTerm_zero_succ (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (base a₁ a₂ : ℝ) (L : ℕ)
    (w : Fin 0 → Fin (d + e)) :
    taylorFormTerm V x y base a₁ a₂ 0 (L + 1) w = 0 := by
  simp only [taylorFormTerm_def, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    exactMultiIndices_zero_succ]
  simp

/-- Level-$L = k$ diagonal term of `taylorFormTerm` depends only on $y(\mathrm{base})$ and
`smoothSignatureLevel x k a₁ a₂`. -/
theorem taylorFormTerm_diag_eq (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (base a₁ a₂ : ℝ) (k : ℕ) (w : Fin k → Fin (d + e)) :
    taylorFormTerm V x y base a₁ a₂ k k w =
      ∑ β : Fin k → Fin d,
        (∏ i : Fin k, vfMat V (w i) (β i) (y base)) * smoothSignatureLevel x k a₁ a₂ β := by
  simp only [taylorFormTerm_def, le_rfl, ↓reduceIte, Nat.sub_self, exactMultiIndices_deg_zero]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_singleton]
  have huniq : (Finset.univ : Finset ((i : Fin k) → Fin 0 → Fin e)) = {fun _ ↦ Fin.elim0} := by
    ext σ; simp [funext_iff, Subsingleton.elim _ Fin.elim0]
  rw [huniq, Finset.sum_singleton, polySigIntegral_deg_zero,
    smoothSignatureLevel_augPath_liftX hx hy]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Truncated level-$N$ Taylor-form tensor approximation $A_{s, t} \in T^{(N)}(\mathbb{R}^{d+e})$
defined by $A_{s, t}^{(k)} = \sum_{L=k}^N B(s; s, t)^{(k, L)}$. -/
noncomputable def taylorFormApprox
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (N : ℕ) (s t : ℝ) : TruncatedTensor (d + e) N :=
  fun k w ↦ ∑ L ∈ Finset.Icc k.1 N, taylorFormTerm V x y s s t k.1 L w

lemma taylorFormApprox_def (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (N : ℕ) (s t : ℝ) :
    taylorFormApprox V x y N s t =
      fun k w ↦ ∑ L ∈ Finset.Icc k.1 N, taylorFormTerm V x y s s t k.1 L w := rfl

@[simp]
theorem taylorFormApprox_zero (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (N : ℕ) (s t : ℝ) :
    taylorFormApprox V x y N s t 0 = fun _ ↦ 1 := by
  funext w
  change ∑ L ∈ Finset.Icc 0 N, taylorFormTerm V x y s s t 0 L w = 1
  rw [Finset.sum_eq_single 0]
  · exact taylorFormTerm_zero_zero V x y s s t w
  · intro L _ hL
    rcases Nat.exists_eq_succ_of_ne_zero hL with ⟨L', rfl⟩
    exact taylorFormTerm_zero_succ V x y s s t L' w
  · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩) hm

private lemma cast_apply_eq {ι : Type*} {α : ι → Type*} (f : (x : ι) → α x)
    {x y : ι} (h : x = y) : cast (congrArg α h) (f x) = f y := by
  subst h; rfl

private def splitFinFun {α : Type*} {k : ℕ} (j : Fin (k + 1)) :
    (Fin k → α) ≃ (Fin j.1 → α) × (Fin (k - j.1) → α) where
  toFun f := (fun i ↦ f ⟨i.1, by omega⟩, fun i ↦ f ⟨j.1 + i.1, by omega⟩)
  invFun p i := if h : i.1 < j.1 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - j.1, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : i.1 < j.1
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.2])
    (funext fun i ↦ by
      have hnot : ¬ j.1 + i.1 < j.1 := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega)))

private def splitFinDep {α : ℕ → Type*} {k : ℕ} (j : Fin (k + 1)) (a : Fin k → ℕ) :
    ((i : Fin k) → α (a i)) ≃
      ((i : Fin j.1) → α (a ⟨i.1, by omega⟩)) ×
      ((i : Fin (k - j.1)) → α (a ⟨j.1 + i.1, by omega⟩)) where
  toFun σ := (fun i ↦ σ ⟨i.1, by omega⟩, fun i ↦ σ ⟨j.1 + i.1, by omega⟩)
  invFun p i :=
    if h : i.1 < j.1 then p.1 ⟨i.1, h⟩
    else cast (congrArg α (congrArg a (Fin.ext (by dsimp; omega))))
      (p.2 ⟨i.1 - j.1, by omega⟩)
  left_inv σ := funext fun i ↦ by
    by_cases h : i.1 < j.1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact cast_apply_eq (α := fun x : Fin k ↦ α (a x)) σ (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun i ↦ by
      have hnot : ¬ j.1 + i.1 < j.1 := by omega
      simp only [hnot, ↓reduceDIte]
      exact cast_apply_eq (α := fun m : Fin (k - j.1) ↦ α (a ⟨j.1 + m.1, by omega⟩)) p.2
        (Fin.ext (by dsimp; omega)))

private lemma taylorFormTerm_split_sum
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (base a₁ u a₂ : ℝ)
    {k L : ℕ} (hkL : k ≤ L) (w : Fin k → Fin (d + e)) (j : Fin (k + 1)) :
    (∑ β : Fin k → Fin d,
      ∑ a ∈ exactMultiIndices k (L - k),
        ∑ σ : (i : Fin k) → Fin (a i) → Fin e,
          (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
          (polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
              (fun i p ↦ liftY (σ ⟨i.1, by omega⟩ p)) (fun i ↦ liftX (β ⟨i.1, by omega⟩)) a₁ u *
           polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
              (fun i p ↦ liftY (σ ⟨j.1 + i.1, by omega⟩ p))
              (fun i ↦ liftX (β ⟨j.1 + i.1, by omega⟩)) u a₂)) =
      ∑ L₁ ∈ Finset.range (L + 1),
        taylorFormTerm V x y base a₁ u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
        taylorFormTerm V x y base u a₂ (k - j.1) (L - L₁) (fun i ↦ w ⟨j.1 + i.1, by omega⟩) := by
  have hprod_split : ∀ (f : Fin k → ℝ),
      (∏ i : Fin k, f i) =
        (∏ i : Fin j.1, f ⟨i.1, by omega⟩) * (∏ i : Fin (k - j.1), f ⟨j.1 + i.1, by omega⟩) := by
    intro f
    have hkj : j.1 + (k - j.1) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)
    have hcast : (∏ i : Fin k, f i) = ∏ i : Fin (j.1 + (k - j.1)), f ⟨i.1, by omega⟩ := by
      refine Finset.prod_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hcast, Fin.prod_univ_add]
    congr 1
  have hsum_split : ∀ (a : Fin k → ℕ),
      (∑ i : Fin k, a i) =
        (∑ i : Fin j.1, a ⟨i.1, by omega⟩) + (∑ i : Fin (k - j.1), a ⟨j.1 + i.1, by omega⟩) := by
    intro a
    have hkj : j.1 + (k - j.1) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)
    have hcast : (∑ i : Fin k, a i) = ∑ i : Fin (j.1 + (k - j.1)), a ⟨i.1, by omega⟩ := by
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hcast, Fin.sum_univ_add]
    congr 1
  let w₁ : Fin j.1 → Fin (d + e) := fun i ↦ w ⟨i.1, by omega⟩
  let w₂ : Fin (k - j.1) → Fin (d + e) := fun i ↦ w ⟨j.1 + i.1, by omega⟩
  let H₁ : (Fin j.1 → Fin d) → (Fin j.1 → ℕ) → ℝ := fun β₁ d₁ ↦
    ∑ σ₁ : (i : Fin j.1) → Fin (d₁ i) → Fin e,
      (∏ i : Fin j.1, (((d₁ i) ! : ℝ)⁻¹ *
        partialDeriv (vfMat V (w₁ i) (β₁ i)) (d₁ i) (σ₁ i) (y base))) *
      polySigIntegral (augPath x y) base j.1 d₁
        (fun i p ↦ liftY (σ₁ i p)) (fun i ↦ liftX (β₁ i)) a₁ u
  let H₂ : (Fin (k - j.1) → Fin d) → (Fin (k - j.1) → ℕ) → ℝ := fun β₂ d₂ ↦
    ∑ σ₂ : (i : Fin (k - j.1)) → Fin (d₂ i) → Fin e,
      (∏ i : Fin (k - j.1), (((d₂ i) ! : ℝ)⁻¹ *
        partialDeriv (vfMat V (w₂ i) (β₂ i)) (d₂ i) (σ₂ i) (y base))) *
      polySigIntegral (augPath x y) base (k - j.1) d₂
        (fun i p ↦ liftY (σ₂ i p)) (fun i ↦ liftX (β₂ i)) u a₂
  have hσ_split : ∀ (β : Fin k → Fin d) (a : Fin k → ℕ),
      (∑ σ : (i : Fin k) → Fin (a i) → Fin e,
        (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
          partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
        (polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
            (fun i p ↦ liftY (σ ⟨i.1, by omega⟩ p))
            (fun i ↦ liftX (β ⟨i.1, by omega⟩)) a₁ u *
         polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
            (fun i p ↦ liftY (σ ⟨j.1 + i.1, by omega⟩ p))
            (fun i ↦ liftX (β ⟨j.1 + i.1, by omega⟩)) u a₂)) =
      H₁ (splitFinFun j β).1 (splitFinFun j a).1 * H₂ (splitFinFun j β).2 (splitFinFun j a).2 := by
    intro β a
    let eσ := splitFinDep (α := fun n ↦ Fin n → Fin e) j a
    have heq := Fintype.sum_equiv eσ
      (fun σ ↦ (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
          partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
        (polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
            (fun i p ↦ liftY (σ ⟨i.1, by omega⟩ p))
            (fun i ↦ liftX (β ⟨i.1, by omega⟩)) a₁ u *
         polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
            (fun i p ↦ liftY (σ ⟨j.1 + i.1, by omega⟩ p))
            (fun i ↦ liftX (β ⟨j.1 + i.1, by omega⟩)) u a₂))
      (fun p ↦
        ((∏ i : Fin j.1, (((a ⟨i.1, by omega⟩) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w₁ i) ((splitFinFun j β).1 i))
              (a ⟨i.1, by omega⟩) (p.1 i) (y base))) *
          polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
            (fun i p' ↦ liftY (p.1 i p')) (fun i ↦ liftX ((splitFinFun j β).1 i)) a₁ u) *
        ((∏ i : Fin (k - j.1), (((a ⟨j.1 + i.1, by omega⟩) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w₂ i) ((splitFinFun j β).2 i))
              (a ⟨j.1 + i.1, by omega⟩) (p.2 i) (y base))) *
          polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
            (fun i p' ↦ liftY (p.2 i p')) (fun i ↦ liftX ((splitFinFun j β).2 i)) u a₂))
      (fun σ ↦ by
        dsimp only [w₁, w₂, splitFinFun, eσ, splitFinDep, Equiv.coe_fn_mk]
        rw [hprod_split]
        ring)
    rw [heq, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    rfl
  have hlhs_eq :
      (∑ β : Fin k → Fin d, ∑ a ∈ exactMultiIndices k (L - k),
        H₁ (splitFinFun j β).1 (splitFinFun j a).1 *
        H₂ (splitFinFun j β).2 (splitFinFun j a).2) =
      ∑ r₁ ∈ Finset.range (L - k + 1),
        (∑ β₁ : Fin j.1 → Fin d, ∑ d₁ ∈ exactMultiIndices j.1 r₁, H₁ β₁ d₁) *
        (∑ β₂ : Fin (k - j.1) → Fin d,
          ∑ d₂ ∈ exactMultiIndices (k - j.1) (L - k - r₁), H₂ β₂ d₂) := by
    have hsplit_a : ∀ (β : Fin k → Fin d),
        (∑ a ∈ exactMultiIndices k (L - k),
          H₁ (splitFinFun j β).1 (splitFinFun j a).1 *
          H₂ (splitFinFun j β).2 (splitFinFun j a).2) =
        ∑ r₁ ∈ Finset.range (L - k + 1),
          ∑ d₁ ∈ exactMultiIndices j.1 r₁,
            ∑ d₂ ∈ exactMultiIndices (k - j.1) (L - k - r₁),
              H₁ (splitFinFun j β).1 d₁ * H₂ (splitFinFun j β).2 d₂ := fun β ↦ by
      have hsig :
          (∑ r₁ ∈ Finset.range (L - k + 1),
            ∑ d₁ ∈ exactMultiIndices j.1 r₁,
              ∑ d₂ ∈ exactMultiIndices (k - j.1) (L - k - r₁),
                H₁ (splitFinFun j β).1 d₁ * H₂ (splitFinFun j β).2 d₂) =
          ∑ p ∈ (Finset.range (L - k + 1)).sigma (fun r₁ ↦
              exactMultiIndices j.1 r₁ ×ˢ exactMultiIndices (k - j.1) (L - k - r₁)),
            H₁ (splitFinFun j β).1 p.2.1 * H₂ (splitFinFun j β).2 p.2.2 := by
        symm
        rw [Finset.sum_sigma]
        simp_rw [Finset.sum_product]
      rw [hsig]
      refine Finset.sum_bij (fun a _ ↦ ⟨∑ i : Fin j.1, a ⟨i.1, by omega⟩, splitFinFun j a⟩)
        (fun a ha ↦ ?_) (fun a₁' _ a₂' _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_exactMultiIndices] at ha
        have hs := hsum_split a
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_exactMultiIndices,
          splitFinFun, Equiv.coe_fn_mk]
        refine ⟨by omega, trivial, by omega⟩
      · have hp2 : splitFinFun j a₁' = splitFinFun j a₂' := by
          have := congrArg Sigma.snd h; simpa using this
        exact (splitFinFun j).injective hp2
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          mem_exactMultiIndices] at hp
        refine ⟨(splitFinFun j).symm p.2, ?_, ?_⟩
        · rw [mem_exactMultiIndices, hsum_split]
          have h1 : (fun i : Fin j.1 ↦ (splitFinFun j).symm p.2 ⟨i.1, by omega⟩) = p.2.1 :=
            congrArg Prod.fst ((splitFinFun j).apply_symm_apply p.2)
          have h2 : (fun i : Fin (k - j.1) ↦ (splitFinFun j).symm p.2 ⟨j.1 + i.1, by omega⟩) =
              p.2.2 := congrArg Prod.snd ((splitFinFun j).apply_symm_apply p.2)
          rw [h1, h2, hp.2.1, hp.2.2]; omega
        · have h1 : (fun i : Fin j.1 ↦ (splitFinFun j).symm p.2 ⟨i.1, by omega⟩) = p.2.1 :=
            congrArg Prod.fst ((splitFinFun j).apply_symm_apply p.2)
          have hfst : (∑ i : Fin j.1, (splitFinFun j).symm p.2 ⟨i.1, by omega⟩) = p.1 := by
            rw [h1, hp.2.1]
          exact Sigma.ext hfst (by simp [(splitFinFun j).apply_symm_apply])
    simp_rw [hsplit_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have hβ := Fintype.sum_equiv (splitFinFun j)
      (fun β ↦ ∑ d₁ ∈ exactMultiIndices j.1 r₁,
        ∑ d₂ ∈ exactMultiIndices (k - j.1) (L - k - r₁),
          H₁ (splitFinFun j β).1 d₁ * H₂ (splitFinFun j β).2 d₂)
      (fun p ↦ ∑ d₁ ∈ exactMultiIndices j.1 r₁,
        ∑ d₂ ∈ exactMultiIndices (k - j.1) (L - k - r₁), H₁ p.1 d₁ * H₂ p.2 d₂)
      (fun _ ↦ rfl)
    rw [hβ, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun a _ ↦ hσ_split β a, hlhs_eq]
  have hrhs_sub :
      (∑ L₁ ∈ Finset.range (L + 1),
        taylorFormTerm V x y base a₁ u j.1 L₁ w₁ *
        taylorFormTerm V x y base u a₂ (k - j.1) (L - L₁) w₂) =
      ∑ L₁ ∈ Finset.Icc j.1 (L - (k - j.1)),
        taylorFormTerm V x y base a₁ u j.1 L₁ w₁ *
        taylorFormTerm V x y base u a₂ (k - j.1) (L - L₁) w₂ := by
    symm
    refine Finset.sum_subset (fun L₁ hL₁ ↦ ?_) (fun L₁ hL₁ hnot ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hL₁ ⊢; omega
    · simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hL₁ hnot
      rcases hnot with hlt | hgt
      · rw [taylorFormTerm_of_lt V x y base a₁ u (k := j.1) (L := L₁) hlt, zero_mul]
      · rw [taylorFormTerm_of_lt V x y base u a₂ (k := k - j.1) (L := L - L₁) (by omega), mul_zero]
  rw [hrhs_sub]
  refine Finset.sum_bij (fun r₁ _ ↦ j.1 + r₁) (fun r₁ hr₁ ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun L₁ hL₁ ↦ ?_) (fun r₁ hr₁ ↦ ?_)
  · simp only [Finset.mem_range, Finset.mem_Icc] at hr₁ ⊢; omega
  · simp only [Finset.mem_Icc] at hL₁
    exact ⟨L₁ - j.1, Finset.mem_range.mpr (by omega), by omega⟩
  · simp only [Finset.mem_range] at hr₁
    have hle1 : j.1 ≤ j.1 + r₁ := by omega
    have hle2 : k - j.1 ≤ L - (j.1 + r₁) := by omega
    rw [taylorFormTerm_def, taylorFormTerm_def]
    simp only [hle1, hle2, ↓reduceIte]
    have h1 : j.1 + r₁ - j.1 = r₁ := by omega
    have h2 : L - (j.1 + r₁) - (k - j.1) = L - k - r₁ := by omega
    rw [h1, h2]

/-- **Exact fixed-base Chen multiplication identity** for `taylorFormTerm`. -/
theorem taylorFormTerm_chen
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (base a₁ u a₂ : ℝ) (k L : ℕ) (w : Fin k → Fin (d + e)) :
    taylorFormTerm V x y base a₁ a₂ k L w =
      ∑ j : Fin (k + 1), ∑ L₁ ∈ Finset.range (L + 1),
        taylorFormTerm V x y base a₁ u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
        taylorFormTerm V x y base u a₂ (k - j.1) (L - L₁) (fun i ↦ w ⟨j.1 + i.1, by omega⟩) := by
  by_cases hkL : k ≤ L
  · rw [taylorFormTerm_def]
    simp only [hkL, ↓reduceIte]
    have hchen : ∀ (β : Fin k → Fin d) (a : Fin k → ℕ)
        (σ : (i : Fin k) → Fin (a i) → Fin e),
        polySigIntegral (augPath x y) base k a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) a₁ a₂ =
          ∑ j : Fin (k + 1),
            polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
              (fun i p ↦ liftY (σ ⟨i.1, by omega⟩ p))
              (fun i ↦ liftX (β ⟨i.1, by omega⟩)) a₁ u *
            polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
              (fun i p ↦ liftY (σ ⟨j.1 + i.1, by omega⟩ p))
              (fun i ↦ liftX (β ⟨j.1 + i.1, by omega⟩)) u a₂ :=
      fun β a σ ↦ polySigIntegral_chen (contDiff_augPath hx hy) base k a _ _ a₁ u a₂
    simp_rw [hchen, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 : ∀ β : Fin k → Fin d,
        (∑ a ∈ exactMultiIndices k (L - k), ∑ σ : (i : Fin k) → Fin (a i) → Fin e,
          ∑ j : Fin (k + 1),
            (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
            (polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
                (fun i p ↦ liftY (σ ⟨i.1, by omega⟩ p))
                (fun i ↦ liftX (β ⟨i.1, by omega⟩)) a₁ u *
             polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
                (fun i p ↦ liftY (σ ⟨j.1 + i.1, by omega⟩ p))
                (fun i ↦ liftX (β ⟨j.1 + i.1, by omega⟩)) u a₂)) =
        ∑ j : Fin (k + 1), ∑ a ∈ exactMultiIndices k (L - k),
          ∑ σ : (i : Fin k) → Fin (a i) → Fin e,
            (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
            (polySigIntegral (augPath x y) base j.1 (fun i ↦ a ⟨i.1, by omega⟩)
                (fun i p ↦ liftY (σ ⟨i.1, by omega⟩ p))
                (fun i ↦ liftX (β ⟨i.1, by omega⟩)) a₁ u *
             polySigIntegral (augPath x y) base (k - j.1) (fun i ↦ a ⟨j.1 + i.1, by omega⟩)
                (fun i p ↦ liftY (σ ⟨j.1 + i.1, by omega⟩ p))
                (fun i ↦ liftX (β ⟨j.1 + i.1, by omega⟩)) u a₂) := fun β ↦ by
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ taylorFormTerm_split_sum V x y base a₁ u a₂ hkL w j
  · rw [taylorFormTerm_of_lt _ _ _ _ _ _ (by omega)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun L₁ hL₁ ↦ ?_
    rw [Finset.mem_range] at hL₁
    by_cases h1 : L₁ < j.1
    · rw [taylorFormTerm_of_lt V x y base a₁ u (k := j.1) (L := L₁) h1, zero_mul]
    · rw [taylorFormTerm_of_lt V x y base u a₂ (k := k - j.1) (L := L - L₁) (by omega), mul_zero]

/-- **Exact algebraic defect decomposition** of `A_{s, u} ⊗ A_{u, t} - A_{s, t}` into
strictly super-threshold tail terms ($L_1 + L_2 > N$) and base-point shift differences
($L_1 + L_2 \le N$), both summed strictly over $j < k$ (so $k - j \ge 1$). -/
theorem taylorFormApprox_defect_eq
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (N : ℕ) (s u t : ℝ) (k : Fin (N + 1)) (w : Fin k.1 → Fin (d + e)) :
    (tensorMul (taylorFormApprox V x y N s u) (taylorFormApprox V x y N u t) -
      taylorFormApprox V x y N s t) k w =
      (∑ j : Fin k.1,
        ∑ L₁ ∈ Finset.Icc j.1 N,
          taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
              taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) +
      (∑ j : Fin k.1,
        ∑ L₁ ∈ Finset.Icc j.1 (N - (k.1 - j.1)),
          taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
             (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)))) := by
  change tensorMul (taylorFormApprox V x y N s u) (taylorFormApprox V x y N u t) k w -
    taylorFormApprox V x y N s t k w = _
  rw [tensorMul_apply]
  simp only [taylorFormApprox_def]
  have hst :
      (∑ L ∈ Finset.Icc k.1 N, taylorFormTerm V x y s s t k.1 L w) =
      ∑ j : Fin (k.1 + 1),
        ∑ L₁ ∈ Finset.Icc j.1 N,
          taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
              taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩) := by
    simp_rw [taylorFormTerm_chen V hx hy s s u t k.1 _ w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let F : ℕ → ℕ → ℝ := fun L₁ L₂ ↦
      taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
      taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)
    change (∑ L ∈ Finset.Icc k.1 N, ∑ L₁ ∈ Finset.range (L + 1), F L₁ (L - L₁)) =
      ∑ L₁ ∈ Finset.Icc j.1 N,
        taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
          ∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
            taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)
    simp_rw [Finset.mul_sum]
    change (∑ L ∈ Finset.Icc k.1 N, ∑ L₁ ∈ Finset.range (L + 1), F L₁ (L - L₁)) =
      ∑ L₁ ∈ Finset.Icc j.1 N, ∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁), F L₁ L₂
    have hL_sub :
        (∑ L ∈ Finset.Icc k.1 N, ∑ L₁ ∈ Finset.range (L + 1), F L₁ (L - L₁)) =
        ∑ L ∈ Finset.Icc k.1 N, ∑ L₁ ∈ Finset.Icc j.1 (L - (k.1 - j.1)), F L₁ (L - L₁) := by
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      rw [Finset.mem_Icc] at hL
      symm
      refine Finset.sum_subset (fun L₁ hL₁ ↦ ?_) (fun L₁ hL₁ hnot ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_range] at hL₁ ⊢; omega
      · simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hL₁ hnot
        rcases hnot with hlt | hgt
        · dsimp only [F]
          rw [taylorFormTerm_of_lt V x y s s u (k := j.1) (L := L₁) hlt, zero_mul]
        · dsimp only [F]
          rw [taylorFormTerm_of_lt V x y s u t (k := k.1 - j.1) (L := L - L₁) (by omega), mul_zero]
    rw [hL_sub, Finset.sum_sigma']
    conv_rhs => rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        have := congrArg Sigma.snd h; simpa using this
      exact Sigma.ext (by omega) (by rw [h2])
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
      · exact Sigma.ext rfl (by simp)
  rw [hst, ← Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
  have hlast :
      (∑ L₁ ∈ Finset.Icc (Fin.last k.1).1 N,
          taylorFormTerm V x y s s u (Fin.last k.1).1 L₁ (fun i ↦ w ⟨i.1, by omega⟩)) *
        (∑ L₂ ∈ Finset.Icc (k.1 - (Fin.last k.1).1) N,
          taylorFormTerm V x y u u t (k.1 - (Fin.last k.1).1) L₂
            (fun i ↦ w ⟨(Fin.last k.1).1 + i.1, by omega⟩)) -
      ∑ L₁ ∈ Finset.Icc (Fin.last k.1).1 N,
        taylorFormTerm V x y s s u (Fin.last k.1).1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
          ∑ L₂ ∈ Finset.Icc (k.1 - (Fin.last k.1).1) (N - L₁),
            taylorFormTerm V x y s u t (k.1 - (Fin.last k.1).1) L₂
              (fun i ↦ w ⟨(Fin.last k.1).1 + i.1, by omega⟩) = 0 := by
    have hzero_sum : ∀ (base : ℝ) (M n : ℕ) (hn : n = 0) (w0 : Fin n → Fin (d + e)),
        (∑ L₂ ∈ Finset.Icc 0 M, taylorFormTerm V x y base u t n L₂ w0) = 1 := by
      rintro base M _ rfl w0
      rw [Finset.sum_eq_single 0]
      · exact taylorFormTerm_zero_zero V x y base u t w0
      · intro L₂ _ hne
        rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨L', rfl⟩
        exact taylorFormTerm_zero_succ V x y base u t L' w0
      · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩) hm
    simp only [Fin.val_last, Nat.sub_self]
    rw [hzero_sum u N _ (Nat.sub_self k.1) _]
    have hr : ∀ L₁ ∈ Finset.Icc k.1 N,
        taylorFormTerm V x y s s u k.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
          (∑ L₂ ∈ Finset.Icc 0 (N - L₁),
            taylorFormTerm V x y s u t (k.1 - k.1) L₂ (fun i ↦ w ⟨k.1 + i.1, by omega⟩)) =
        taylorFormTerm V x y s s u k.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) := fun L₁ _ ↦ by
      rw [hzero_sum s (N - L₁) _ (Nat.sub_self k.1) _, mul_one]
    rw [Finset.sum_congr rfl hr, mul_one, sub_self]
  rw [hlast, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_castSucc]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsplit_L₂ : ∀ L₁ ∈ Finset.Icc j.1 N,
      (∑ L₂ ∈ Finset.Icc (k.1 - j.1) N,
          taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) =
        (∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
          taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) +
        (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
          taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) := by
    intro L₁ hL₁
    rw [Finset.mem_Icc] at hL₁
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (k.1 - j.1) N) (fun L₂ ↦ N < L₁ + L₂)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext L₂
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    omega
  have hterm_eq : ∀ L₁ ∈ Finset.Icc j.1 N,
      taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
        (∑ L₂ ∈ Finset.Icc (k.1 - j.1) N,
          taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
      taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
        (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
          taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) =
      taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
        (∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
          taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) +
      taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
        ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
            taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
         (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
            taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩))) :=
    fun L₁ hL₁ ↦ by rw [hsplit_L₂ L₁ hL₁]; ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
  congr 1
  symm
  refine Finset.sum_subset (fun L₁ hL₁ ↦ ?_) (fun L₁ hL₁ hnot ↦ ?_)
  · simp only [Finset.mem_Icc] at hL₁ ⊢; omega
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hL₁ hnot
    have hempty : Finset.Icc (k.1 - j.1) (N - L₁) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    simp only [hempty, Finset.sum_empty, sub_self, mul_zero]

/-- **Exact base-point shift identity** expressing the difference of truncated Taylor-form
sums anchored at `u` versus `s` as a finite sum of multivariate Taylor remainders `taylorRem`
of products of vector-field partial derivatives multiplied by `polySigIntegral` anchored at `u`. -/
theorem taylorFormTerm_base_shift_eq
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {m R : ℕ} (w : Fin m → Fin (d + e))
    (hV : ∀ (i : Fin m) (β : Fin d), ContDiff ℝ R (vfMat V (w i) β))
    (s u t : ℝ) :
    (∑ L₂ ∈ Finset.Icc m (m + R), taylorFormTerm V x y u u t m L₂ w) -
      (∑ L₂ ∈ Finset.Icc m (m + R), taylorFormTerm V x y s u t m L₂ w) =
      ∑ β : Fin m → Fin d,
        ∑ c ∈ boundedMultiIndices m R,
          ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
            taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w i) (β i)) (c i) (τ i) z)
              (R - ∑ i : Fin m, c i) (y s) (y u - y s) *
            (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
            polySigIntegral (augPath x y) u m c
              (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t := by
  have hsum_bounded : ∀ (base : ℝ),
      (∑ L₂ ∈ Finset.Icc m (m + R), taylorFormTerm V x y base u t m L₂ w) =
      ∑ β : Fin m → Fin d,
        ∑ a ∈ boundedMultiIndices m R,
          ∑ σ : (i : Fin m) → Fin (a i) → Fin e,
            (∏ i : Fin m, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
            polySigIntegral (augPath x y) base m a
              (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) u t := fun base ↦ by
    have hreindex :
        (∑ L₂ ∈ Finset.Icc m (m + R), taylorFormTerm V x y base u t m L₂ w) =
        ∑ r ∈ Finset.range (R + 1),
          ∑ β : Fin m → Fin d,
            ∑ a ∈ exactMultiIndices m r,
              ∑ σ : (i : Fin m) → Fin (a i) → Fin e,
                (∏ i : Fin m, (((a i) ! : ℝ)⁻¹ *
                  partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y base))) *
                polySigIntegral (augPath x y) base m a
                  (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) u t := by
      symm
      refine Finset.sum_bij (fun r _ ↦ m + r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun L₂ hL₂ ↦ ?_) (fun r _ ↦ ?_)
      · simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
      · simp only [Finset.mem_Icc] at hL₂
        exact ⟨L₂ - m, Finset.mem_range.mpr (by omega), by omega⟩
      · have hle : m ≤ m + r := by omega
        rw [taylorFormTerm_def]
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hreindex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_range, mem_exactMultiIndices,
        mem_boundedMultiIndices] at hp ⊢; omega
    · simp only [Finset.mem_sigma, mem_exactMultiIndices] at hp₁ hp₂
      exact Sigma.ext (by rw [← hp₁.2, ← hp₂.2, h]) (by simp [h])
    · rw [mem_boundedMultiIndices] at ha
      exact ⟨⟨∑ i, a i, a⟩, by simp [Finset.mem_sigma, Finset.mem_range,
        mem_exactMultiIndices]; omega, rfl⟩
  have hshift_s : ∀ (β : Fin m → Fin d) (a : Fin m → ℕ), a ∈ boundedMultiIndices m R →
      (∑ σ : (i : Fin m) → Fin (a i) → Fin e,
        (∏ i : Fin m, (((a i) ! : ℝ)⁻¹ *
          partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s))) *
        polySigIntegral (augPath x y) s m a
          (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) u t) =
      ∑ c ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i + 1)),
        ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
          (∏ i : Fin m, (((a i - c i) ! : ℝ)⁻¹ *
            iteratedFDeriv ℝ (a i - c i) (partialDeriv (vfMat V (w i) (β i)) (c i) (τ i)) (y s)
              (fun _ ↦ y u - y s))) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x y) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t := fun β a ha ↦ by
    rw [mem_boundedMultiIndices] at ha
    have hcont_x : ∀ i : Fin m, Continuous (fun r ↦ deriv (augPath x y) r (liftX (β i))) :=
      fun i ↦ (continuous_apply (liftX (β i))).comp
        ((contDiff_augPath hx hy).continuous_deriv le_rfl)
    have hcont_y : ∀ (i : Fin m) (p : Fin e), Continuous (fun r ↦ y r p - y s p) :=
      fun _ p ↦ ((continuous_apply p).comp hy.continuous).sub continuous_const
    have hcont_yu : ∀ (p : Fin e), Continuous (fun r ↦ y r p - y u p) :=
      fun p ↦ ((continuous_apply p).comp hy.continuous).sub continuous_const
    have hpull_in :
        (∑ σ : (i : Fin m) → Fin (a i) → Fin e,
          (∏ i : Fin m, (((a i) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s))) *
          polySigIntegral (augPath x y) s m a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) u t) =
        iterSimplexIntegral m (fun i r ↦
          (((a i) ! : ℝ)⁻¹ *
            iteratedFDeriv ℝ (a i) (vfMat V (w i) (β i)) (y s) (fun _ ↦ y r - y s)) *
          deriv (augPath x y) r (liftX (β i))) u t := by
      have h1 : ∀ σ : (i : Fin m) → Fin (a i) → Fin e,
          (∏ i : Fin m, (((a i) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s))) *
          polySigIntegral (augPath x y) s m a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) u t =
          iterSimplexIntegral m (fun i r ↦
            (((a i) ! : ℝ)⁻¹ * partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s)) *
            ((∏ p : Fin (a i), (y r (σ i p) - y s (σ i p))) *
              deriv (augPath x y) r (liftX (β i)))) u t := fun σ ↦ by
        rw [polySigIntegral_eq_iterSimplexIntegral, ← iterSimplexIntegral_mul_const]
        exact iterSimplexIntegral_congr_fun (fun i r ↦ by simp) u t
      rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, ← iterSimplexIntegral_sum_univ m
        (ι := fun i ↦ Fin (a i) → Fin e)
        (fun i σi r ↦ (((a i) ! : ℝ)⁻¹ * partialDeriv (vfMat V (w i) (β i)) (a i) σi (y s)) *
          ((∏ p : Fin (a i), (y r (σi p) - y s (σi p))) *
            deriv (augPath x y) r (liftX (β i))))
        (fun i σi ↦ continuous_const.mul
          ((continuous_finsetProd _ fun p _ ↦ hcont_y i (σi p)).mul (hcont_x i))) u t]
      refine iterSimplexIntegral_congr_fun (fun i r ↦ ?_) u t
      rw [iteratedFDeriv_diag_eq_sum_partialDeriv, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σi _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    rw [hpull_in]
    have hsplit_inc : ∀ (i : Fin m) (r : ℝ),
        (((a i) ! : ℝ)⁻¹ *
          iteratedFDeriv ℝ (a i) (vfMat V (w i) (β i)) (y s) (fun _ ↦ y r - y s)) *
        deriv (augPath x y) r (liftX (β i)) =
        ∑ ci ∈ Finset.range (a i + 1), ∑ τi : Fin ci → Fin e,
          ((((a i - ci) ! : ℝ)⁻¹ *
            iteratedFDeriv ℝ (a i - ci) (partialDeriv (vfMat V (w i) (β i)) ci τi) (y s)
              (fun _ ↦ y u - y s)) * ((ci ! : ℝ)⁻¹)) *
          ((∏ p : Fin ci, (y r (τi p) - y u (τi p))) *
            deriv (augPath x y) r (liftX (β i))) := fun i r ↦ by
      have hai : a i ≤ R :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans ha
      have hVi : ContDiff ℝ (a i) (vfMat V (w i) (β i)) :=
        (hV i (β i)).of_le (by norm_cast)
      have hinc : y r - y s = (y u - y s) + (y r - y u) := by abel
      rw [hinc, inv_factorial_iteratedFDeriv_add_eq_sum hVi (y s) (y u - y s) (y r - y u),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun ci _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τi _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    rw [iterSimplexIntegral_congr_fun hsplit_inc u t]
    rw [iterSimplexIntegral_sum_finset m (fun i ↦ Finset.range (a i + 1))
      (fun i ci r ↦ ∑ τi : Fin ci → Fin e,
        ((((a i - ci) ! : ℝ)⁻¹ *
          iteratedFDeriv ℝ (a i - ci) (partialDeriv (vfMat V (w i) (β i)) ci τi) (y s)
            (fun _ ↦ y u - y s)) * ((ci ! : ℝ)⁻¹)) *
        ((∏ p : Fin ci, (y r (τi p) - y u (τi p))) *
          deriv (augPath x y) r (liftX (β i))))
      (fun i ci ↦ continuous_finsetSum _ fun τi _ ↦
        continuous_const.mul ((continuous_finsetProd _ fun p _ ↦ hcont_yu (τi p)).mul
          (hcont_x i))) u t]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [iterSimplexIntegral_sum_univ m (ι := fun i ↦ Fin (c i) → Fin e)
      (fun i τi r ↦ ((((a i - c i) ! : ℝ)⁻¹ *
          iteratedFDeriv ℝ (a i - c i) (partialDeriv (vfMat V (w i) (β i)) (c i) τi) (y s)
            (fun _ ↦ y u - y s)) * (((c i) ! : ℝ)⁻¹)) *
        ((∏ p : Fin (c i), (y r (τi p) - y u (τi p))) *
          deriv (augPath x y) r (liftX (β i))))
      (fun i τi ↦ continuous_const.mul ((continuous_finsetProd _ fun p _ ↦ hcont_yu (τi p)).mul
        (hcont_x i))) u t]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [iterSimplexIntegral_mul_const, Finset.prod_mul_distrib,
      polySigIntegral_eq_iterSimplexIntegral]
    congr 1
    exact iterSimplexIntegral_congr_fun (fun i r ↦ by simp) u t
  rw [hsum_bounded u, hsum_bounded s, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ hshift_s β a ha]
  have hswap_ac :
      (∑ a ∈ boundedMultiIndices m R,
        ∑ c ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i + 1)),
          ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
            (∏ i : Fin m, (((a i - c i) ! : ℝ)⁻¹ *
              iteratedFDeriv ℝ (a i - c i) (partialDeriv (vfMat V (w i) (β i)) (c i) (τ i)) (y s)
                (fun _ ↦ y u - y s))) *
            (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
            polySigIntegral (augPath x y) u m c
              (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t) =
      ∑ c ∈ boundedMultiIndices m R,
        ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
          taylorPoly (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w i) (β i)) (c i) (τ i) z)
            (R - ∑ i : Fin m, c i) (y s) (y u - y s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x y) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t := by
    have hbij :
        (∑ a ∈ boundedMultiIndices m R,
          ∑ c ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i + 1)),
            ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
              (∏ i : Fin m, (((a i - c i) ! : ℝ)⁻¹ *
                iteratedFDeriv ℝ (a i - c i)
                  (partialDeriv (vfMat V (w i) (β i)) (c i) (τ i)) (y s)
                  (fun _ ↦ y u - y s))) *
              (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
              polySigIntegral (augPath x y) u m c
                (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t) =
        ∑ c ∈ boundedMultiIndices m R,
          ∑ b ∈ boundedMultiIndices m (R - ∑ i : Fin m, c i),
            ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
              (∏ i : Fin m, (((b i) ! : ℝ)⁻¹ *
                iteratedFDeriv ℝ (b i) (partialDeriv (vfMat V (w i) (β i)) (c i) (τ i)) (y s)
                  (fun _ ↦ y u - y s))) *
              (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
              polySigIntegral (augPath x y) u m c
                (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t := by
      rw [Finset.sum_sigma']
      conv_rhs => rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, fun i ↦ p.1 i - p.2 i⟩)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, mem_boundedMultiIndices, Fintype.mem_piFinset,
          Finset.mem_range] at hp ⊢
        have hle : ∀ i, p.2 i ≤ p.1 i := fun i ↦ Nat.lt_succ_iff.mp (hp.2 i)
        have hsum_le : (∑ i : Fin m, p.2 i) ≤ ∑ i : Fin m, p.1 i :=
          Finset.sum_le_sum fun i _ ↦ hle i
        have hsum_sub : (∑ i : Fin m, (p.1 i - p.2 i)) + ∑ i : Fin m, p.2 i =
            ∑ i : Fin m, p.1 i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
        exact ⟨hsum_le.trans hp.1, by omega⟩
      · simp only [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range] at hp₁ hp₂
        have hc : p₁.2 = p₂.2 := congrArg Sigma.fst h
        have hb : (fun i ↦ p₁.1 i - p₁.2 i) = fun i ↦ p₂.1 i - p₂.2 i := by
          have := congrArg Sigma.snd h; simpa using this
        have ha : p₁.1 = p₂.1 := funext fun i ↦ by
          have h1 := Nat.lt_succ_iff.mp (hp₁.2 i)
          have h2 := Nat.lt_succ_iff.mp (hp₂.2 i)
          have hbi := congrFun hb i
          have hci := congrFun hc i
          omega
        exact Sigma.ext ha (by rw [hc])
      · simp only [Finset.mem_sigma, mem_boundedMultiIndices] at hq
        refine ⟨⟨fun i ↦ q.1 i + q.2 i, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, mem_boundedMultiIndices, Fintype.mem_piFinset,
            Finset.mem_range, Finset.sum_add_distrib]
          exact ⟨by omega, fun i ↦ by omega⟩
        · exact Sigma.ext rfl (by simp)
    rw [hbij]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    congr 2
    rw [mem_boundedMultiIndices] at hc
    have hcd : ∀ i : Fin m, ContDiff ℝ (R - ∑ j : Fin m, c j)
        (partialDeriv (vfMat V (w i) (β i)) (c i) (τ i)) := fun i ↦ by
      have hci : c i ≤ ∑ j : Fin m, c j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hc' : (∑ j : Fin m, c j) ≤ R := hc
      have hle : (R - ∑ j : Fin m, c j) + c i ≤ R := by omega
      have hVi : ContDiff ℝ (((R - ∑ j : Fin m, c j) + c i : ℕ)) (vfMat V (w i) (β i)) :=
        (hV i (β i)).of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hle))
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (c i) ↦ Fin e → ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (c i) ↦ Fin e → ℝ) ℝ
          (fun p ↦ basisVec (τ i p))
      exact ev.contDiff.comp (hVi.iteratedFDeriv_right (i := c i)
        (m := R - ∑ j : Fin m, c j) (by norm_cast))
    exact (taylorPoly_fin_prod hcd (y s) (y u - y s)).symm
  rw [hswap_ac, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.prod_mul_distrib, taylorRem_def, add_sub_cancel]
  ring

end TaylorForm

end ProbabilityTheory
