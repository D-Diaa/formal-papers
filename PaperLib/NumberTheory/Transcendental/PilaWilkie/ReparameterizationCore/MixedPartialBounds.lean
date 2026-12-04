module

public import PaperLib.Analysis.AnalyticOMinimality.PiecewiseSmooth
public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated Coordinate Partial Derivatives and Stage-Upgrade Bounds

Mixed coordinate partial derivatives and the chain-rule stage-upgrade inequality used in the
multivariate Yomdin–Gromov $C^r$ reparameterization induction on open positive unit cubes
`PaperLib.Real.posUnitCube (d + 1)`.

## Main definitions

- `PaperLib.Real.iterPartial`: iterated coordinate partial derivative
  $\partial_\sigma f = \partial_{\sigma_0} \cdots \partial_{\sigma_{q-1}} f$.
- `PaperLib.Real.uCount`: count of horizontal coordinates in a partial-derivative index tuple.
- `PaperLib.Real.HasTupleBound`: stage-$k$ mixed partial-derivative bound on $(0, 1)^{d+1}$.

## Main results

- `PaperLib.Real.isSmoothBoundedParam_of_hasTupleBound`: converts a full stage-$r$ mixed
  partial-derivative bound into a total Fréchet `PaperLib.Real.IsSmoothBoundedParam` bound.
- `PaperLib.Real.hasTupleBound_comp_left`: chain-rule upgrade from stage $k$ to stage $k + 1$
  along a $C^r$-bounded base reparameterization `(u, v) ↦ (θ u, v)`.
- `PaperLib.Real.abs_partialDeriv_comp_phi_le_of_greedy`: horizontal partial-derivative bound
  derived from greedy Gram–Schmidt selection.

## References

- Y. Yomdin, *Volume growth and entropy*, Israel J. Math. 57 (1987), no. 3, 285–300.
- M. Gromov, *Entropy, homology and semialgebraic geometry*, Astérisque 145–146 (1987), 225–240.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
-/

public section

open Filter Real Real.OMinimalStructure Set Topology

namespace PaperLib.Real

/-! ### Iterated Coordinate Partial Derivatives and Mixed Bounds -/

private lemma partialDeriv_eq {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := rfl

private lemma update_append_natAdd {p n : ℕ} (w : Fin p → ℝ) (y : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    Function.update (Fin.append w y) (Fin.natAdd p k) t =
      Fin.append w (Function.update y k t) := by
  ext q; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) q
  · simp [Function.update_of_ne (fun h : Fin.castAdd n a = Fin.natAdd p k ↦ by
      have := congrArg Fin.val h; simp at this; omega)]
  · by_cases hbk : b = k
    · subst hbk; simp
    · simp [Function.update_of_ne (fun h : Fin.natAdd p b = Fin.natAdd p k ↦ hbk <|
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)), Function.update_of_ne hbk]

private lemma update_snoc_last {d : ℕ} (u : Fin d → ℝ) (v s : ℝ) :
    Function.update (Fin.snoc (α := fun _ ↦ ℝ) u v) (Fin.last d) s = Fin.snoc u s := by
  ext k; exact Fin.lastCases (by simp) (fun _ ↦ by simp) k

private lemma snoc_last_add {p d : ℕ} (wu : Fin (p + d) → ℝ) (v : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) wu v (Fin.last (p + d)) = v := by simp

private lemma snoc_append_eq {p d : ℕ} (w : Fin p → ℝ) (u : Fin d → ℝ) (v : ℝ) :
    Fin.snoc (Fin.append w u) v = Fin.append w (Fin.snoc u v) := by
  ext k; refine Fin.addCases (m := p) (n := d + 1) (fun a ↦ ?_)
    (fun b ↦ Fin.lastCases ?_ (fun c ↦ ?_) b) k
  · rw [Fin.append_left, show Fin.castAdd (d + 1) a = (Fin.castAdd d a).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Fin.snoc_last, show Fin.natAdd p (Fin.last d) = Fin.last (p + d) by
      ext; simp, snoc_last_add]
  · rw [Fin.append_right, Fin.snoc_castSucc, show Fin.natAdd p c.castSucc =
      (Fin.natAdd p c).castSucc by ext; simp, Fin.snoc_castSucc, Fin.append_right]

private lemma append_eq_snoc_init {p d : ℕ} (w : Fin p → ℝ) (y : Fin (d + 1) → ℝ) :
    Fin.append w y = Fin.snoc (Fin.append w (Fin.init y)) (y (Fin.last d)) := by
  rw [snoc_append_eq, Fin.snoc_init_self]

private lemma snoc_eq_append_one {m : ℕ} (w : Fin m → ℝ) (t : Fin 1 → ℝ) :
    Fin.snoc w (t 0) = Fin.append w t := by
  ext k; refine Fin.lastCases ?_ (fun a ↦ ?_) k
  · rw [Fin.snoc_last, show Fin.last m = Fin.natAdd m 0 by ext; simp, Fin.append_right]
  · rw [Fin.snoc_castSucc, show a.castSucc = Fin.castAdd 1 a by ext; simp, Fin.append_left]

private lemma splitLeft_init {p d : ℕ} (z : Fin (p + (d + 1)) → ℝ) :
    splitLeft (Fin.init z) = splitLeft (p := p) (n := d + 1) z :=
  funext fun _ ↦ congrArg z (Fin.ext rfl)

private lemma splitRight_init {p d : ℕ} (z : Fin (p + (d + 1)) → ℝ) :
    splitRight (p := p) (n := d) (Fin.init z) = Fin.init (splitRight (p := p) (n := d + 1) z) :=
  funext fun _ ↦ congrArg z (Fin.ext rfl)

private lemma last_eq_splitRight_last {p d : ℕ} (z : Fin (p + (d + 1)) → ℝ) :
    z (Fin.last (p + d)) = splitRight (p := p) (n := d + 1) z (Fin.last d) :=
  congrArg z (Fin.ext rfl)

/-- Appending a coordinate in `(0, 1)` to a point of `posUnitCube d` stays in `posUnitCube (d +
1)`. -/
theorem snoc_mem_posUnitCube {d : ℕ} {u : Fin d → ℝ} {v : ℝ}
    (hu : u ∈ posUnitCube d) (hv : v ∈ Ioo (0 : ℝ) 1) : Fin.snoc u v ∈ posUnitCube (d + 1) :=
  mem_posUnitCube_iff.mpr fun k ↦
    Fin.lastCases (by simpa using hv) (fun i ↦ by simpa using (mem_posUnitCube_iff.mp hu) i) k

/-- Dropping the last coordinate of a point in `posUnitCube (d + 1)` stays in `posUnitCube d`. -/
theorem init_mem_posUnitCube {d : ℕ} {y : Fin (d + 1) → ℝ} (hy : y ∈ posUnitCube (d + 1)) :
    Fin.init y ∈ posUnitCube d :=
  mem_posUnitCube_iff.mpr fun i ↦ (mem_posUnitCube_iff.mp hy) i.castSucc

/-- Coordinate partial derivatives agree at interior points of an open set on which two functions
agree. -/
theorem partialDeriv_congr_open {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (p : Fin n)
    {f g : (Fin n → ℝ) → ℝ} (hfg : EqOn f g U) {x : Fin n → ℝ} (hx : x ∈ U) :
    partialDeriv p f x = partialDeriv p g x := by
  have hcont : Continuous (fun s : ℝ ↦ Function.update x p s) := continuous_pi fun k ↦ by
    by_cases h : k = p
    · subst h; simpa using continuous_id'
    · simp only [Function.update_of_ne h]; exact continuous_const
  have hev : (fun s : ℝ ↦ f (Function.update x p s)) =ᶠ[𝓝 (x p)]
      fun s ↦ g (Function.update x p s) := Filter.eventually_of_mem
    (hcont.continuousAt.preimage_mem_nhds
      (by simpa [Function.update_eq_self] using hUo.mem_nhds hx)) fun _ hs ↦ hfg hs
  exact hev.deriv_eq

private lemma hasDerivAt_update_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) (f' (Pi.single i 1)) (x i) := by
  rw [show (fun t : ℝ ↦ f (Function.update x i t)) =
      f ∘ fun t : ℝ ↦ x + (t - x i) • Pi.single i (1 : ℝ) from funext fun t ↦ congrArg f <| by
        ext k; by_cases h : k = i
        · subst h; simp
        · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]]
  exact (by simpa using hf : HasFDerivAt f f' _).comp_hasDerivAt (x i) (by
    simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i 1)).const_add x)

private lemma partialDeriv_eq_fderiv_single {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin n) {x : Fin n → ℝ} (hx : x ∈ U) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) :=
  (hasDerivAt_update_eq_fderiv
    ((hf.contDiffAt (hUo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt i).deriv

private lemma partialDeriv_iteratedFDeriv_basis {n r q : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hqr : q + 1 ≤ r) (hf : ContDiffOn ℝ (r : WithTop ℕ∞) f U)
    (k : Fin n) (σ : Fin q → Fin n) {x : Fin n → ℝ} (hx : x ∈ U) :
    partialDeriv k (fun y ↦ iteratedFDeriv ℝ q f y (fun m ↦ Pi.single (σ m) 1)) x =
      iteratedFDeriv ℝ (q + 1) f x (fun m ↦ Pi.single (Fin.cons (α := fun _ ↦ Fin n) k σ m) 1) := by
  have hcd : ContDiffOn ℝ 1 (fun y ↦ iteratedFDeriv ℝ q f y (fun m ↦ Pi.single (σ m) 1)) U :=
    fun y hy ↦ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin q ↦ Fin n → ℝ) ℝ
      (fun m ↦ Pi.single (σ m) 1)).contDiff.contDiffAt.comp y ((hf.contDiffAt
      (hUo.mem_nhds hy)).iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + q ≤
        r)))).contDiffWithinAt
  rw [partialDeriv_eq_fderiv_single hUo hcd k hx]
  exact (((hf.contDiffAt (hUo.mem_nhds hx)).iteratedFDeriv_right (m := 1)
    (by rw [add_comm]; exact_mod_cast hqr)).differentiableAt
    one_ne_zero).iteratedFDeriv_succ_apply_left' (m := fun m : Fin (q + 1) ↦
      (Pi.single (Fin.cons (α := fun _ ↦ Fin n) k σ m) (1 : ℝ) : Fin n → ℝ)) |>.symm

/-- Iterated coordinate partial derivative $\partial_\sigma f = \partial_{\sigma_0} \cdots
\partial_{\sigma_{q-1}} f$ on `Fin n → ℝ`. -/
noncomputable def iterPartial {n : ℕ} :
    ∀ {q : ℕ}, (Fin q → Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, f => f
  | _ + 1, σ, f => partialDeriv (σ 0) (iterPartial (fun k ↦ σ k.succ) f)

/-- Taking the empty-tuple iterated coordinate partial derivative leaves a function unchanged. -/
@[simp]
theorem iterPartial_zero {n : ℕ} (σ : Fin 0 → Fin n) (f : (Fin n → ℝ) → ℝ) :
    iterPartial σ f = f := by rfl

/-- Step identity unfolding `PaperLib.Real.iterPartial` at `q + 1`. -/
@[simp]
theorem iterPartial_succ {n q : ℕ} (σ : Fin (q + 1) → Fin n) (f : (Fin n → ℝ) → ℝ) :
    iterPartial σ f = partialDeriv (σ 0) (iterPartial (fun k ↦ σ k.succ) f) := by rfl

private lemma iterPartial_cast {n q₁ q₂ : ℕ} (h : q₁ = q₂) (σ : Fin q₂ → Fin n)
    (f : (Fin n → ℝ) → ℝ) : iterPartial (σ ∘ Fin.cast h) f = iterPartial σ f := by subst h; rfl

private lemma iterPartial_snoc {n : ℕ} :
    ∀ {q : ℕ} (σ : Fin q → Fin n) (i : Fin n) (f : (Fin n → ℝ) → ℝ),
      iterPartial (Fin.snoc (α := fun _ ↦ Fin n) σ i) f = iterPartial σ (partialDeriv i f)
  | 0, _, _, _ => rfl
  | q + 1, σ, i, f => by
      change partialDeriv (Fin.snoc (α := fun _ ↦ Fin n) σ i 0) (iterPartial
        (fun k : Fin (q + 1) ↦ Fin.snoc (α := fun _ ↦ Fin n) σ i k.succ) f) = _
      rw [show Fin.snoc (α :=
        fun _ ↦ Fin n) σ i 0 = σ 0 by rw [← Fin.castSucc_zero, Fin.snoc_castSucc],
        show (fun k : Fin (q + 1) ↦ Fin.snoc (α := fun _ ↦ Fin n) σ i k.succ) =
          Fin.snoc (α := fun _ ↦ Fin n) (fun k : Fin q ↦ σ k.succ) i from funext fun k ↦
            Fin.lastCases (by simp) (fun j ↦ by
              rw [show j.castSucc.succ = j.succ.castSucc by ext; simp, Fin.snoc_castSucc,
                Fin.snoc_castSucc]) k, iterPartial_snoc]; rfl

private lemma iterPartial_append {n : ℕ} :
    ∀ {q₁ q₂ : ℕ} (σ₁ : Fin q₁ → Fin n) (σ₂ : Fin q₂ → Fin n) (f : (Fin n → ℝ) → ℝ),
      iterPartial (Fin.append σ₁ σ₂) f = iterPartial σ₁ (iterPartial σ₂ f)
  | 0, q₂, σ₁, σ₂, f => by
      rw [show Fin.append σ₁ σ₂ = σ₂ ∘ Fin.cast (Nat.zero_add q₂) from funext fun k ↦
        Fin.addCases (fun a ↦ a.elim0) (fun b ↦ by
          have h2 : Fin.cast (Nat.zero_add q₂) (Fin.natAdd 0 b) = b := by ext; simp
          simp only [Function.comp_apply, Fin.append_right, h2]) k, iterPartial_cast]; rfl
  | q₁ + 1, q₂, σ₁, σ₂, f => by
      rw [show Fin.append σ₁ σ₂ = Fin.cons (α := fun _ ↦ Fin n) (σ₁ 0)
          (Fin.append (fun k ↦ σ₁ k.succ) σ₂) ∘ Fin.cast (Nat.succ_add q₁ q₂) from funext fun k ↦
          Fin.addCases (fun a ↦ Fin.cases (by simp [Fin.append_left, show Fin.cast
            (Nat.succ_add q₁ q₂) (Fin.castAdd q₂ 0) = 0 by ext; simp]) (fun a' ↦ by
            simp [Fin.append_left, show Fin.cast (Nat.succ_add q₁ q₂) (Fin.castAdd q₂ a'.succ) =
              (Fin.castAdd q₂ a').succ by ext; simp]) a) (fun b ↦ by
            simp [Fin.append_right, show Fin.cast (Nat.succ_add q₁ q₂) (Fin.natAdd (q₁ + 1) b) =
              (Fin.natAdd q₁ b).succ by ext; simp; omega]) k, iterPartial_cast]
      change partialDeriv (σ₁ 0) (iterPartial (Fin.append (fun k ↦ σ₁ k.succ) σ₂) f) = _
      rw [iterPartial_append]; rfl

private lemma iterPartial_congr_open {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) :
    ∀ {q : ℕ} (σ : Fin q → Fin n) {f g : (Fin n → ℝ) → ℝ}, EqOn f g U →
      EqOn (iterPartial σ f) (iterPartial σ g) U
  | 0, _, _, _, hfg => hfg
  | _ + 1, σ, _, _, hfg => fun _ hx ↦
      partialDeriv_congr_open hUo (σ 0) (iterPartial_congr_open hUo _ hfg) hx

/-- Iterated coordinate partial derivatives of order $q \le r$ of a $C^r$ function on an open set
are $C^{r - q}$. -/
theorem contDiffOn_iterPartial {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) :
    ∀ {r q : ℕ} (σ : Fin q → Fin n) {f : (Fin n → ℝ) → ℝ}, q ≤ r →
      ContDiffOn ℝ (r : WithTop ℕ∞) f U →
        ContDiffOn ℝ ((r - q : ℕ) : WithTop ℕ∞) (iterPartial σ f) U
  | _, 0, _, _, _, hf => by simpa [iterPartial] using hf
  | r, q + 1, σ, f, hqr, hf => Real.OMinimalStructure.contDiffOn_partialDeriv_of_contDiffOn_succ hUo
      ((contDiffOn_iterPartial hUo (fun k ↦ σ k.succ) (Nat.le_of_succ_le hqr) hf).of_le
        (by exact_mod_cast (by omega : r - (q + 1) + 1 ≤ r - q))) (σ 0)

private lemma iterPartial_eq_iteratedFDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) :
    ∀ {r q : ℕ} (σ : Fin q → Fin n) {f : (Fin n → ℝ) → ℝ}, q ≤ r →
      ContDiffOn ℝ (r : WithTop ℕ∞) f U →
      EqOn (iterPartial σ f) (fun x ↦ iteratedFDeriv ℝ q f x (fun m ↦ Pi.single (σ m) 1)) U
  | _, 0, _, _, _, _, _, _ => by simp [iterPartial, iteratedFDeriv_zero_apply]
  | _, _ + 1, σ, f, hqr, hf, x, hx => by
      rw [iterPartial, partialDeriv_congr_open hUo (σ 0)
          (iterPartial_eq_iteratedFDeriv hUo (fun k ↦ σ k.succ) (Nat.le_of_succ_le hqr) hf) hx,
        partialDeriv_iteratedFDeriv_basis hUo hqr hf (σ 0) (fun k ↦ σ k.succ) hx]
      congr 1; funext m; refine Fin.cases rfl (fun _ ↦ rfl) m

/-- Every iterated coordinate partial derivative of order $q \le r$ of a $C^r$-bounded
parameterization is bounded by $M$. -/
theorem abs_iterPartial_le_of_isSmoothBoundedParam {d n r q : ℕ}
    {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : IsSmoothBoundedParam r 1 F) (hqr : q ≤ r)
    (σ : Fin q → Fin d) {x : Fin d → ℝ} (hx : x ∈ posUnitCube d) (i : Fin n) :
    |iterPartial σ (fun t ↦ F t i) x| ≤ 1 := by
  obtain ⟨hcd, hbd⟩ := isSmoothBoundedParam_iff.mp hF
  rw [iterPartial_eq_iteratedFDeriv (isOpen_posUnitCube d) σ hqr (contDiffOn_pi.mp hcd i) hx]
  have hle := (iteratedFDeriv ℝ q (fun t ↦ F t i) x).le_opNorm
    (fun m ↦ (Pi.single (σ m) 1 : Fin d → ℝ))
  rw [Real.norm_eq_abs, Finset.prod_eq_one fun _ _ ↦ by rw [Pi.norm_single, Real.norm_eq_abs,
    abs_one], mul_one] at hle
  exact hle.trans (hbd q hqr x hx i)

private lemma partialDeriv_comm {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (i j : Fin n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U) {x : Fin n → ℝ} (hx : x ∈ U) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  change iterPartial ![i, j] f x = iterPartial ![j, i] f x
  rw [iterPartial_eq_iteratedFDeriv hUo (r := 2) (q := 2) ![i, j] le_rfl hf hx,
    iterPartial_eq_iteratedFDeriv hUo (r := 2) (q := 2) ![j, i] le_rfl hf hx]
  dsimp only; have hf2 := hf.contDiffAt (hUo.mem_nhds hx)
  have hev : ∀ u v : Fin n → ℝ, iteratedFDeriv ℝ 2 f x ![u, v] = fderiv ℝ (fderiv ℝ f) x u v :=
    fun u v ↦ by
      rw [((hf2.iteratedFDeriv_right (m := 1) (i := 1) (by norm_num)).differentiableAt
        one_ne_zero).iteratedFDeriv_succ_apply_left' (m := ![u, v]),
        show (fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.tail ![u, v])) =
          (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f from funext fun _ ↦ by
            simp [iteratedFDeriv_one_apply],
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x ((hf2.fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv]; simp
  rw [show (fun m : Fin 2 ↦ (Pi.single (![i, j] m) (1 : ℝ) : Fin n → ℝ)) =
      ![Pi.single i 1, Pi.single j 1] from by ext m k; fin_cases m <;> simp,
    show (fun m : Fin 2 ↦ (Pi.single (![j, i] m) (1 : ℝ) : Fin n → ℝ)) =
      ![Pi.single j 1, Pi.single i 1] from by ext m k; fin_cases m <;> simp, hev, hev]
  exact (hf2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq _ _

private lemma iterPartial_add_open {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) :
    ∀ {q : ℕ} (σ : Fin q → Fin n) {f g : (Fin n → ℝ) → ℝ},
      ContDiffOn ℝ (q : WithTop ℕ∞) f U → ContDiffOn ℝ (q : WithTop ℕ∞) g U →
      EqOn (iterPartial σ (fun y ↦ f y + g y)) (fun y ↦ iterPartial σ f y + iterPartial σ g y) U
  | 0, _, _, _, _, _, _, _ => rfl
  | q + 1, σ, f, g, hf, hg, x, hx => by
      rw [iterPartial,
        partialDeriv_congr_open hUo (σ 0) (iterPartial_add_open hUo (fun k ↦ σ k.succ)
        (hf.of_le (by exact_mod_cast Nat.le_succ q))
          (hg.of_le (by exact_mod_cast Nat.le_succ q))) hx]
      exact ((Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one hUo
        (by simpa using contDiffOn_iterPartial hUo (fun k ↦ σ k.succ) (Nat.le_succ q) hf) x hx (σ 0)
        ).add (Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one hUo
        (by simpa using contDiffOn_iterPartial hUo (fun k ↦ σ k.succ) (Nat.le_succ q) hg) x hx
        (σ 0))).deriv

private lemma iterPartial_sum_open {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (hUo : IsOpen U)
    {q : ℕ} (σ : Fin q → Fin n) (s : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ a ∈ s, ContDiffOn ℝ (q : WithTop ℕ∞) (F a) U) :
    EqOn (iterPartial σ (fun y ↦ ∑ a ∈ s, F a y)) (fun y ↦ ∑ a ∈ s, iterPartial σ (F a) y) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x hx
      rw [show (fun y ↦ ∑ a ∈ (∅ : Finset ι), F a y) = fun _ ↦ (0 : ℝ) from by ext; simp,
        iterPartial_eq_iteratedFDeriv hUo σ le_rfl contDiffOn_const hx]; cases q <;> simp
  | insert a s ha ih =>
      intro x hx
      have hadd := iterPartial_add_open hUo σ (hF a (Finset.mem_insert_self a s))
        (ContDiffOn.sum fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) hx
      have hih := ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) hx; dsimp only at hadd hih ⊢
      rw [show (fun y ↦ ∑ b ∈ insert a s, F b y) = fun y ↦ F a y + ∑ b ∈ s, F b y from
        funext fun y ↦ Finset.sum_insert ha, hadd, hih, Finset.sum_insert ha]

/-- Counts the number of entries in a multi-index tuple `σ : Fin q → Fin (d + 1)` lying in the first
`d` coordinates. -/
def uCount {d q : ℕ} (σ : Fin q → Fin (d + 1)) : ℕ :=
  (Finset.univ.filter fun m : Fin q ↦ σ m ≠ Fin.last d).card

/-- Recurrence for `PaperLib.Real.uCount` under `Fin.cons`. -/
theorem uCount_cons {d q : ℕ} (i : Fin (d + 1)) (σ : Fin q → Fin (d + 1)) :
    uCount (Fin.cons (α :=
      fun _ ↦ Fin (d + 1)) i σ) = (if i ≠ Fin.last d then 1 else 0) + uCount σ :=
  by simp only [uCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma uCount_snoc {d q : ℕ} (σ : Fin q → Fin (d + 1)) (i : Fin (d + 1)) :
    uCount (Fin.snoc (α :=
      fun _ ↦ Fin (d + 1)) σ i) = uCount σ + (if i ≠ Fin.last d then 1 else 0) :=
  by simp only [uCount, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma uCount_append {d q₁ q₂ : ℕ} (σ₁ : Fin q₁ → Fin (d + 1)) (σ₂ : Fin q₂ → Fin (d + 1)) :
    uCount (Fin.append σ₁ σ₂) = uCount σ₁ + uCount σ₂ := by
  simp only [uCount, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- If `uCount σ = 0`, then every entry of `σ` equals `Fin.last d`. -/
theorem eq_last_of_uCount_eq_zero {d q : ℕ} {σ : Fin q → Fin (d + 1)} (h : uCount σ = 0)
    (m : Fin q) : σ m = Fin.last d := by
  by_contra hne; have hpos : 0 < uCount σ :=
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩⟩; omega

private lemma abs_iterPartial_mul_le {d : ℕ} {U : Set (Fin (d + 1) → ℝ)} (hUo : IsOpen U) :
    ∀ (q : ℕ) (σ : Fin q → Fin (d + 1)) {f g : (Fin (d + 1) → ℝ) → ℝ} {Mf Mg : ℝ},
      0 ≤ Mf → 0 ≤ Mg → ContDiffOn ℝ (q : WithTop ℕ∞) f U → ContDiffOn ℝ (q : WithTop ℕ∞) g U →
      (∀ (l : ℕ) (δ : Fin l → Fin (d + 1)), l ≤ q → uCount δ ≤ uCount σ →
        ∀ z ∈ U, |iterPartial δ f z| ≤ Mf) →
      (∀ (l : ℕ) (δ : Fin l → Fin (d + 1)), l ≤ q → uCount δ ≤ uCount σ →
        ∀ z ∈ U, |iterPartial δ g z| ≤ Mg) →
      ∀ z ∈ U, |iterPartial σ (fun y ↦ f y * g y) z| ≤ (2 : ℝ) ^ q * Mf * Mg
  | 0, _, _, _, Mf, _, hMf, _, _, _, hfbd, hgbd, z, hz => by
      rw [iterPartial, pow_zero, one_mul, abs_mul]
      exact mul_le_mul (hfbd 0 Fin.elim0 le_rfl (by simp [uCount]) z hz)
        (hgbd 0 Fin.elim0 le_rfl (by simp [uCount]) z hz) (abs_nonneg _) hMf
  | q + 1, σ, f, g, Mf, Mg, hMf, hMg, hf, hg, hfbd, hgbd, z, hz => by
      let σ' := Fin.init σ; let i := σ (Fin.last q)
      have hσ_eq : σ = Fin.snoc (α := fun _ ↦ Fin (d + 1)) σ' i := (Fin.snoc_init_self σ).symm
      have hu_eq : uCount σ = uCount σ' + (if i ≠ Fin.last d then 1 else 0) := by
        rw [hσ_eq, uCount_snoc]
      have hmul : EqOn (partialDeriv i (fun y ↦ f y * g y))
          (fun y ↦ partialDeriv i f y * g y + f y * partialDeriv i g y) U := fun x hx ↦ by
        simpa [partialDeriv_eq, Function.update_eq_self, Pi.mul_def] using
          ((Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one hUo
            (hf.of_le (by exact_mod_cast (by omega : 1 ≤ q + 1))) x hx i).mul
            (Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one hUo
            (hg.of_le (by exact_mod_cast (by omega : 1 ≤ q + 1))) x hx i)).deriv
      have hdf := Real.OMinimalStructure.contDiffOn_partialDeriv_of_contDiffOn_succ hUo hf i
      have hdg := Real.OMinimalStructure.contDiffOn_partialDeriv_of_contDiffOn_succ hUo hg i
      have hfq : ContDiffOn ℝ (q : WithTop ℕ∞) f U := hf.of_le (by exact_mod_cast Nat.le_succ q)
      have hgq : ContDiffOn ℝ (q : WithTop ℕ∞) g U := hg.of_le (by exact_mod_cast Nat.le_succ q)
      rw [hσ_eq, iterPartial_snoc, iterPartial_congr_open hUo σ' hmul hz,
        iterPartial_add_open hUo σ' (hdf.mul hgq) (hfq.mul hdg) hz]
      have hA := abs_iterPartial_mul_le hUo q σ' hMf hMg hdf hgq (fun l δ hl hu y hy ↦ by
          rw [← iterPartial_snoc]
          exact hfbd (l + 1) (Fin.snoc δ i) (by omega) (by rw [uCount_snoc, hu_eq]; omega) y hy)
        (fun l δ hl hu y hy ↦ hgbd l δ (by omega) (by omega) y hy) z hz
      have hB := abs_iterPartial_mul_le hUo q σ' hMf hMg hfq hdg
        (fun l δ hl hu y hy ↦ hfbd l δ (by omega) (by omega) y hy) (fun l δ hl hu y hy ↦ by
          rw [← iterPartial_snoc]
          exact hgbd (l +
            1) (Fin.snoc δ i) (by omega) (by rw [uCount_snoc, hu_eq]; omega) y hy) z hz
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ _ + _ := add_le_add hA hB
        _ = (2 : ℝ) ^ (q + 1) * Mf * Mg := by rw [pow_succ]; ring

private lemma norm_multilinear_le_of_basis {n : ℕ} :
    ∀ (p : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ Fin n → ℝ) ℝ) {M : ℝ},
      0 ≤ M → (∀ σ : Fin p → Fin n, |L (fun m ↦ Pi.single (σ m) 1)| ≤ M) → ‖L‖ ≤ (n : ℝ) ^ p * M
  | 0, L, M, hM, hL => L.opNorm_le_bound (by positivity) fun v ↦ by
      rw [Real.norm_eq_abs, show v = fun m : Fin 0 ↦ Pi.single (Fin.elim0 m) (1 : ℝ) from
        funext fun m ↦ m.elim0]; simpa using hL Fin.elim0
  | p + 1, L, M, hM, hL => L.opNorm_le_bound (by positivity) fun v ↦ by
      have hdec : L v = ∑ i : Fin n, v 0 i * L (Fin.cons (Pi.single i 1) (Fin.tail v)) := by
        have hv0 : v 0 = ∑ i : Fin n, v 0 i • Pi.single i (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [show L v = L.toMultilinearMap (Function.update v 0 (∑ i, v 0 i • Pi.single i 1)) by
            rw [← hv0, Function.update_eq_self]; rfl, L.toMultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [L.toMultilinearMap.map_update_smul, smul_eq_mul]
          exact congrArg (v 0 i * L ·) (funext fun m ↦ Fin.cases (by simp) (fun _ ↦ by
            simp [Fin.tail]) m)
      rw [Real.norm_eq_abs, hdec]
      calc _ ≤ ∑ i : Fin n, |v 0 i| * |L (Fin.cons (Pi.single i 1) (Fin.tail v))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ _i : Fin n, ‖v 0‖ * ((n : ℝ) ^ p * M * ∏ k : Fin p, ‖v k.succ‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v 0) i)
              (((Real.norm_eq_abs _ ▸ (L.curryLeft (Pi.single i 1)).le_opNorm (Fin.tail v)).trans
                (mul_le_mul_of_nonneg_right (norm_multilinear_le_of_basis p
                  (L.curryLeft (Pi.single i 1)) hM fun σ ↦ by
                    simpa [ContinuousMultilinearMap.curryLeft_apply, ← show (fun m : Fin (p + 1) ↦
                        (Pi.single (Fin.cons (α := fun _ ↦ Fin n) i σ m) (1 : ℝ) : Fin n → ℝ)) =
                        Fin.cons (Pi.single i (1 : ℝ)) (fun k ↦ Pi.single (σ k) (1 : ℝ)) from
                        funext fun m ↦ Fin.cases (by simp) (fun _ ↦ by simp) m]
                      using hL (Fin.cons i σ))
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))) (abs_nonneg _) (norm_nonneg _)
        _ = (n : ℝ) ^ (p + 1) * M * ∏ m : Fin (p + 1), ‖v m‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Fin.prod_univ_succ, pow_succ]; ring

/-- Stage-$k$ mixed partial-derivative bound: $f$ is $C^r$ on `(0, 1)^{d+1}` and $|\partial_\sigma
f(z)| \le M$ whenever $q \le r$ and `uCount σ ≤ k`. -/
def HasTupleBound (r k : ℕ) (M : ℝ) {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ (r : WithTop ℕ∞) f (posUnitCube (d + 1)) ∧
    ∀ (q : ℕ) (σ : Fin q → Fin (d + 1)), q ≤ r → uCount σ ≤ k →
      ∀ z ∈ posUnitCube (d + 1), |iterPartial σ f z| ≤ M

/-- Logical equivalence unfolding `PaperLib.Real.HasTupleBound`. -/
@[grind =]
theorem hasTupleBound_iff {r k : ℕ} {M : ℝ} {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ} :
    HasTupleBound r k M f ↔
      ContDiffOn ℝ (r : WithTop ℕ∞) f (posUnitCube (d + 1)) ∧
        ∀ (q : ℕ) (σ : Fin q → Fin (d + 1)), q ≤ r → uCount σ ≤ k →
          ∀ z ∈ posUnitCube (d + 1), |iterPartial σ f z| ≤ M := by
  rfl

/-- Regularity projection from `PaperLib.Real.HasTupleBound`. -/
theorem HasTupleBound.contDiffOn {r k : ℕ} {M : ℝ} {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (h : HasTupleBound r k M f) : ContDiffOn ℝ (r : WithTop ℕ∞) f (posUnitCube (d + 1)) :=
  h.1

/-- Iterated partial-derivative bound projection from `PaperLib.Real.HasTupleBound`. -/
theorem HasTupleBound.abs_iterPartial_le {r k : ℕ} {M : ℝ} {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (h : HasTupleBound r k M f) {q : ℕ} (σ : Fin q → Fin (d + 1)) (hqr : q ≤ r)
    (hu : uCount σ ≤ k) {z : Fin (d + 1) → ℝ} (hz : z ∈ posUnitCube (d + 1)) :
    |iterPartial σ f z| ≤ M :=
  h.2 q σ hqr hu z hz

/-- A full stage-$r$ mixed partial-derivative bound yields a total Fréchet `IsSmoothBoundedParam`
bound. -/
theorem isSmoothBoundedParam_of_hasTupleBound {r d n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {F : (Fin (d + 1) → ℝ) → (Fin n → ℝ)} (hF : ∀ i : Fin n, HasTupleBound r r M (fun z ↦ F z i)) :
    IsSmoothBoundedParam r ((d + 1 : ℝ) ^ r * M) F := by
  refine isSmoothBoundedParam_iff.mpr ⟨contDiffOn_pi.mpr fun i ↦ (hF i).1, fun q hqr z hz i ↦ ?_⟩
  refine (norm_multilinear_le_of_basis q _ hM fun σ ↦ ?_).trans (by
    push_cast; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hqr) hM)
  have heq := iterPartial_eq_iteratedFDeriv (isOpen_posUnitCube (d + 1)) σ hqr (hF i).1 hz
  dsimp only at heq; rw [← heq]
  exact (hF i).2 q σ hqr (((Finset.card_filter_le _ _).trans_eq (by simp)).trans hqr) z hz

/-- When every entry of `σ` equals `Fin.last d`, `iterPartial σ f` equals the one-variable
`iteratedDeriv` in the last coordinate. -/
theorem iterPartial_all_last_eq_iteratedDeriv {d : ℕ} :
    ∀ {r q : ℕ} (σ : Fin q → Fin (d + 1)) {f : (Fin (d + 1) → ℝ) → ℝ},
      q ≤ r → (∀ m : Fin q, σ m = Fin.last d) →
      ContDiffOn ℝ (r : WithTop ℕ∞) f (posUnitCube (d + 1)) →
      ∀ u ∈ posUnitCube d, ∀ v ∈ Ioo (0 : ℝ) 1,
        iterPartial σ f (Fin.snoc u v) = iteratedDeriv q (fun s : ℝ ↦ f (Fin.snoc u s)) v
  | _, 0, _, _, _, _, _, _, _, _, _ => by simp [iterPartial]
  | r, q + 1, σ, f, hqr, hlast, hf, u, hu, v, hv => by
      rw [iterPartial, hlast 0, partialDeriv_eq, Fin.snoc_last, iteratedDeriv_succ]
      have hev : (fun s : ℝ ↦ iterPartial (fun k ↦ σ k.succ) f
            (Function.update (Fin.snoc u v) (Fin.last d) s)) =ᶠ[𝓝 v]
          fun s : ℝ ↦ iteratedDeriv q (fun t : ℝ ↦ f (Fin.snoc u t)) s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun s hs ↦ by
          dsimp only; rw [update_snoc_last]
          exact iterPartial_all_last_eq_iteratedDeriv (fun k ↦ σ k.succ) (Nat.le_of_succ_le hqr)
            (fun k ↦ hlast k.succ) hf u hu s hs
      exact hev.deriv_eq

private lemma iterPartial_comm_of_all_last {d : ℕ} {U : Set (Fin (d + 1) → ℝ)} (hUo : IsOpen U)
    (p : Fin d) :
    ∀ {q : ℕ} (σ : Fin q → Fin (d + 1)) {h : (Fin (d + 1) → ℝ) → ℝ},
      (∀ m : Fin q, σ m = Fin.last d) → ContDiffOn ℝ ((q + 1 : ℕ) : WithTop ℕ∞) h U →
      EqOn (iterPartial σ (partialDeriv p.castSucc h))
        (partialDeriv p.castSucc (iterPartial σ h)) U
  | 0, _, _, _, _, _, _ => rfl
  | q + 1, σ, h, hlast, hh, x, hx => by
      rw [iterPartial, partialDeriv_congr_open hUo (σ 0) (iterPartial_comm_of_all_last hUo p
          (fun k ↦ σ k.succ) (fun k ↦ hlast k.succ)
          (hh.of_le (by exact_mod_cast Nat.le_succ (q + 1)))) hx,
        partialDeriv_comm hUo (σ 0) p.castSucc ((contDiffOn_iterPartial hUo (fun k ↦ σ k.succ)
          (by omega : q ≤ q + 1 + 1) hh).of_le (by exact_mod_cast (by omega : 2 ≤ q + 1 + 1 - q)))
          hx]; rfl

private lemma partialDeriv_comp_phi_last {d : ℕ} {θ : (Fin d → ℝ) → (Fin d → ℝ)}
    (g : (Fin (d + 1) → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) :
    partialDeriv (Fin.last d) (fun y ↦ g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) z =
      partialDeriv (Fin.last d) g (Fin.snoc (θ (Fin.init z)) (z (Fin.last d))) := by
  simp only [partialDeriv_eq, Fin.snoc_last]
  refine congrArg (fun φ ↦ deriv φ (z (Fin.last d))) (funext fun s ↦ congrArg g ?_)
  rw [update_snoc_last, Function.update_self]; congr 1; ext i; simp

private lemma iterPartial_all_last_comp_phi {d : ℕ} {θ : (Fin d → ℝ) → (Fin d → ℝ)} :
    ∀ {q : ℕ} (σ : Fin q → Fin (d + 1)) (g : (Fin (d + 1) → ℝ) → ℝ),
      (∀ m : Fin q, σ m = Fin.last d) → ∀ z : Fin (d + 1) → ℝ,
        iterPartial σ (fun y ↦ g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) z =
          iterPartial σ g (Fin.snoc (θ (Fin.init z)) (z (Fin.last d)))
  | 0, _, _, _, _ => rfl
  | _ + 1, σ, g, hlast, z => by
      conv_lhs => rw [iterPartial, hlast 0]
      conv_rhs => rw [iterPartial, hlast 0]
      rw [show iterPartial (fun k ↦ σ k.succ)
            (fun y ↦ g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) =
          fun y ↦ iterPartial (fun k ↦ σ k.succ) g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))
          from funext fun y ↦ iterPartial_all_last_comp_phi _ g (fun k ↦ hlast k.succ) y,
        partialDeriv_comp_phi_last]

private lemma partialDeriv_comp_theta_vsel {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    {θ : (Fin d → ℝ) → (Fin d → ℝ)} {v_s : (Fin d → ℝ) → ℝ}
    (hg : ContDiffOn ℝ 1 g (posUnitCube (d + 1))) (hθ : ContDiffOn ℝ 1 θ (posUnitCube d))
    (hθ_maps : MapsTo θ (posUnitCube d) (posUnitCube d)) (hv : ContDiffOn ℝ 1 v_s (posUnitCube d))
    (hv_maps : MapsTo v_s (posUnitCube d) (Ioo (0 : ℝ) 1)) (p : Fin d) {u : Fin d → ℝ}
    (hu : u ∈ posUnitCube d) :
    partialDeriv p (fun t ↦ g (Fin.snoc (θ t) (v_s t))) u =
      (∑ a : Fin d, partialDeriv a.castSucc g (Fin.snoc (θ u) (v_s u)) *
        partialDeriv p (fun t ↦ θ t a) u) +
      partialDeriv (Fin.last d) g (Fin.snoc (θ u) (v_s u)) * partialDeriv p v_s u := by
  have hpt := snoc_mem_posUnitCube (hθ_maps hu) (hv_maps hu)
  have hg_at := ((hg.contDiffAt ((isOpen_posUnitCube (d + 1)).mem_nhds hpt)).differentiableAt
    one_ne_zero).hasFDerivAt
  let vel : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ)
    (fun a : Fin d ↦ partialDeriv p (fun t ↦ θ t a) u) (partialDeriv p v_s u)
  have hcurve : HasDerivAt (fun s : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (θ (Function.update u p s))
      (v_s (Function.update u p s))) vel (u p) := by
    let L : Fin (d + 1) → ℝ →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (vel k)
    rw [hasDerivAt_iff_hasFDerivAt, ← show ContinuousLinearMap.pi L =
        ContinuousLinearMap.toSpanSingleton ℝ vel by ext t; simp [L]]
    exact hasFDerivAt_pi.mpr fun k ↦ Fin.lastCases
      (by simpa [L, vel] using (Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one
        (isOpen_posUnitCube d) hv u hu p).hasFDerivAt)
      (fun a ↦ by simpa [L,
        vel] using (Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one
        (isOpen_posUnitCube d) (contDiffOn_pi.mp hθ a) u hu p).hasFDerivAt) k
  change deriv (g ∘ fun s : ℝ ↦ Fin.snoc (θ (Function.update u p s)) (v_s (Function.update u p s)))
    (u p) = _
  rw [((by simpa [Function.update_eq_self] using hg_at :
      HasFDerivAt g _ _).comp_hasDerivAt (u p) hcurve).deriv,
    show vel = (∑ a : Fin d, partialDeriv p (fun t ↦ θ t a) u • Pi.single a.castSucc (1 : ℝ)) +
      partialDeriv p v_s u • Pi.single (Fin.last d) (1 : ℝ) by
      ext k; refine Fin.lastCases (by simp [vel, Finset.sum_apply, (Fin.castSucc_ne_last _).symm])
        (fun a ↦ by simp [vel, Finset.sum_apply, Pi.single_apply, Fin.castSucc_ne_last]) k,
    map_add, map_sum, map_smul, smul_eq_mul, mul_comm (partialDeriv p v_s u),
    partialDeriv_eq_fderiv_single (isOpen_posUnitCube (d + 1)) hg (Fin.last d) hpt]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm,
      partialDeriv_eq_fderiv_single (isOpen_posUnitCube (d + 1)) hg a.castSucc hpt]

private lemma partialDeriv_comp_phi_castSucc {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    {θ : (Fin d → ℝ) → (Fin d → ℝ)} (hg : ContDiffOn ℝ 1 g (posUnitCube (d + 1)))
    (hθ : ContDiffOn ℝ 1 θ (posUnitCube d)) (hθ_maps : MapsTo θ (posUnitCube d) (posUnitCube d))
    (p : Fin d) {z : Fin (d + 1) → ℝ} (hz : z ∈ posUnitCube (d + 1)) :
    partialDeriv p.castSucc (fun y ↦ g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) z =
      ∑ a : Fin d, partialDeriv a.castSucc g (Fin.snoc (θ (Fin.init z)) (z (Fin.last d))) *
        partialDeriv p (fun s ↦ θ s a) (Fin.init z) := by
  have heq : partialDeriv p.castSucc (fun y ↦ g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) z =
      partialDeriv p (fun t ↦ g (Fin.snoc (θ t) (z (Fin.last d)))) (Fin.init z) := by
    simp only [partialDeriv_eq]
    refine congrArg (fun φ ↦ deriv φ (z p.castSucc)) (funext fun s ↦ congrArg g ?_)
    rw [show Fin.init (Function.update z p.castSucc s) = Function.update (Fin.init z) p s from by
        ext a; by_cases ha : a = p
        · subst ha; simp [Fin.init]
        · simp [Fin.init, Function.update_of_ne ha,
            Function.update_of_ne ((Fin.castSucc_injective d).ne ha)],
      Function.update_of_ne (Fin.castSucc_ne_last p).symm]
  rw [heq, partialDeriv_comp_theta_vsel hg hθ hθ_maps contDiffOn_const
    (fun _ _ ↦ (mem_posUnitCube_iff.mp hz) (Fin.last d)) p (init_mem_posUnitCube hz)]
  simp [partialDeriv_eq]

/-- Chain-rule stage upgrade: precomposing a stage-$k$ bounded function with `(u, v) ↦ (θ u, v)`
upgrades it to stage `k + 1` once the boundary horizontal partials are bounded. -/
theorem hasTupleBound_comp_left {d r k : ℕ} {M M₁ : ℝ} (hM : 0 ≤ M)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : HasTupleBound r k M f) {θ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hθ : IsSmoothBoundedParam r 1 θ) (hθ_maps : MapsTo θ (posUnitCube d) (posUnitCube d))
    (hstep : ∀ (m : ℕ) (τ : Fin m → Fin (d + 1)), m + 1 ≤ r → uCount τ = k →
      ∀ (p : Fin d) (z : Fin (d + 1) → ℝ), z ∈ posUnitCube (d + 1) →
        |partialDeriv p.castSucc
          (fun y ↦ iterPartial τ f (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) z| ≤ M₁) :
    HasTupleBound r (k + 1) (max M M₁ * (max 1 ((d : ℝ) * (2 : ℝ) ^ r)) ^ r)
      (fun y ↦ f (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) := by
  let Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun y ↦ Fin.snoc (θ (Fin.init y)) (y (Fin.last d))
  have hΦ_maps : MapsTo Φ (posUnitCube (d + 1)) (posUnitCube (d + 1)) := fun _ hz ↦
    snoc_mem_posUnitCube (hθ_maps (init_mem_posUnitCube hz)) ((mem_posUnitCube_iff.mp hz) _)
  have hθ_proj : IsSmoothBoundedParam r 1 (fun y : Fin (d + 1) → ℝ ↦ θ (Fin.init y)) :=
    hθ.comp_proj Fin.castSucc
  have hΦ_cd : ContDiffOn ℝ (r : WithTop ℕ∞) Φ (posUnitCube (d + 1)) :=
    contDiffOn_pi.mpr fun k ↦ Fin.lastCases
      (by simpa [Φ] using (contDiff_coord (Fin.last d)).contDiffOn.of_le le_top)
      (fun a ↦ by simpa [Φ] using contDiffOn_pi.mp (isSmoothBoundedParam_iff.mp hθ_proj).1 a) k
  let B0 : ℝ := max M M₁; let C : ℝ := max 1 ((d : ℝ) * (2 : ℝ) ^ r)
  have hB0 : 0 ≤ B0 := hM.trans (le_max_left _ _); have hC1 : 1 ≤ C := le_max_left _ _
  have hind : ∀ (q : ℕ), q ≤ r → ∀ (m : ℕ) (σ : Fin q → Fin (d + 1)) (τ : Fin m → Fin (d + 1)),
      q + m ≤ r → uCount τ ≤ k → uCount σ + uCount τ ≤ k + 1 →
      ∀ z ∈ posUnitCube (d + 1), |iterPartial σ (fun y ↦ iterPartial τ f (Φ y)) z| ≤
        B0 * C ^ q := by
    intro q; induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hqr m σ τ hqm hτk hστ z hz; cases q with
      | zero => rw [iterPartial, pow_zero, mul_one]
                exact (hf.2 m τ (by omega) hτk (Φ z) (hΦ_maps hz)).trans (le_max_left _ _)
      | succ q' =>
        let σ' := Fin.init σ; let idx := σ (Fin.last q')
        have hσ_eq : σ = Fin.snoc (α := fun _ ↦ Fin (d + 1)) σ' idx := (Fin.snoc_init_self σ).symm
        rw [hσ_eq] at hστ ⊢; rw [iterPartial_snoc]
        refine Fin.lastCases (fun hστ ↦ ?_) (fun p hστ ↦ ?_) idx hστ
        · rw [iterPartial_congr_open (isOpen_posUnitCube (d + 1)) σ'
            (fun y _ ↦ partialDeriv_comp_phi_last (iterPartial τ f) y) hz]
          exact (ih q' (Nat.lt_succ_self q') (by omega) (m + 1) σ' (Fin.cons (Fin.last d) τ)
            (by omega) (by rw [uCount_cons]; simpa using hτk)
            (by rw [uCount_snoc] at hστ; rw [uCount_cons]
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hστ ⊢
                exact hστ) z hz).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1 (Nat.le_succ q')) hB0)
        · have hu_snoc : uCount σ' + 1 + uCount τ ≤ k + 1 := by
            rw [uCount_snoc] at hστ; simpa [Fin.castSucc_ne_last] using hστ
          have hg_cd := contDiffOn_iterPartial (isOpen_posUnitCube (d + 1)) τ (by omega) hf.1
          by_cases hτ_eq : uCount τ = k
          · have hσ'0 : uCount σ' = 0 := by omega
            have hlast := eq_last_of_uCount_eq_zero hσ'0
            have hcomp_τ : ContDiffOn ℝ ((q' + 1 : ℕ) : WithTop ℕ∞)
                (fun y ↦ iterPartial τ f (Φ y)) (posUnitCube (d + 1)) :=
              (hg_cd.of_le (by exact_mod_cast (by omega : q' + 1 ≤ r - m))).comp
                (hΦ_cd.of_le (by exact_mod_cast (by omega : q' + 1 ≤ r))) hΦ_maps
            rw [iterPartial_comm_of_all_last (isOpen_posUnitCube (d + 1)) p σ' hlast hcomp_τ hz,
              partialDeriv_congr_open (isOpen_posUnitCube (d + 1)) p.castSucc (fun y _ ↦ by
                rw [iterPartial_all_last_comp_phi σ' (iterPartial τ f) hlast y,
                  ← iterPartial_append]) hz]
            exact (hstep (q' + m) (Fin.append σ' τ) (by omega)
              (by rw [uCount_append, hσ'0, hτ_eq, zero_add]) p z hz).trans
              ((le_max_right M M₁).trans (le_mul_of_one_le_right hB0 (one_le_pow₀ hC1)))
          · let A : Fin d → (Fin (d + 1) → ℝ) → ℝ :=
              fun a y ↦ iterPartial (Fin.cons a.castSucc τ) f (Φ y)
            let B : Fin d → (Fin (d + 1) → ℝ) → ℝ :=
              fun a y ↦ partialDeriv p (fun s ↦ θ s a) (Fin.init y)
            have hA_cd : ∀ a : Fin d, ContDiffOn ℝ (q' : WithTop ℕ∞) (A a) (posUnitCube (d + 1)) :=
              fun a ↦ ((contDiffOn_iterPartial (isOpen_posUnitCube (d + 1))
                (Fin.cons a.castSucc τ) (by omega) hf.1).of_le
                  (by exact_mod_cast (by omega : q' ≤ r - (m + 1)))).comp
                (hΦ_cd.of_le (by exact_mod_cast (by omega : q' ≤ r))) hΦ_maps
            have hB_eq : ∀ a : Fin d, B a =
                partialDeriv p.castSucc (fun y : Fin (d + 1) → ℝ ↦ θ (Fin.init y) a) := fun a ↦ by
              ext y; simp only [B, partialDeriv_eq]
              refine congrArg (fun φ ↦ deriv φ (y p.castSucc))
                (funext fun s ↦ congrArg (fun u ↦ θ u a) ?_)
              ext b; by_cases hb : b = p
              · subst hb; simp [Fin.init]
              · simp [Fin.init, Function.update_of_ne hb,
                  Function.update_of_ne ((Fin.castSucc_injective d).ne hb)]
            have hB_cd : ∀ a : Fin d, ContDiffOn ℝ (q' : WithTop ℕ∞) (B a) (posUnitCube (d + 1)) :=
              fun a ↦ hB_eq a ▸ Real.OMinimalStructure.contDiffOn_partialDeriv_of_contDiffOn_succ
                (isOpen_posUnitCube (d + 1)) ((contDiffOn_pi.mp
                  (isSmoothBoundedParam_iff.mp hθ_proj).1 a).of_le
                  (by exact_mod_cast (by omega : q' + 1 ≤ r))) p.castSucc
            have hchain : EqOn (partialDeriv p.castSucc (fun y ↦ iterPartial τ f (Φ y)))
                (fun y ↦ ∑ a : Fin d, A a y * B a y) (posUnitCube (d + 1)) := fun y hy ↦
              partialDeriv_comp_phi_castSucc (hg_cd.of_le (by exact_mod_cast (by omega : 1 ≤
                r - m)))
                ((isSmoothBoundedParam_iff.mp hθ).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)))
                hθ_maps p hy
            rw [iterPartial_congr_open (isOpen_posUnitCube (d + 1)) σ' hchain hz,
              iterPartial_sum_open (isOpen_posUnitCube (d + 1)) σ' Finset.univ
                (fun a _ ↦ (hA_cd a).mul (hB_cd a)) hz]
            calc _ ≤ ∑ a : Fin d, |iterPartial σ' (fun y ↦ A a y * B a y) z| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _a : Fin d, (2 : ℝ) ^ q' * (B0 * C ^ q') * 1 :=
                  Finset.sum_le_sum fun a _ ↦ abs_iterPartial_mul_le (isOpen_posUnitCube (d + 1)) q'
                    σ' (by positivity) zero_le_one (hA_cd a) (hB_cd a)
                    (fun l δ hl _ y hy ↦ (ih l (by omega) (by omega) (m + 1) δ
                      (Fin.cons a.castSucc τ) (by omega)
                      (by rw [uCount_cons]; simp [Fin.castSucc_ne_last]; omega)
                      (by rw [uCount_cons]; simp [Fin.castSucc_ne_last]; omega) y hy).trans
                      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1 hl) hB0))
                    (fun l δ hl _ y hy ↦ by
                      rw [hB_eq a, ← iterPartial_snoc]
                      exact abs_iterPartial_le_of_isSmoothBoundedParam hθ_proj (by omega)
                        (Fin.snoc δ p.castSucc) hy a) z hz
              _ = ((d : ℝ) * (2 : ℝ) ^ q') * (B0 * C ^ q') := by
                  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul]; ring
              _ ≤ C * (B0 * C ^ q') := mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : q' ≤ r))
                    (Nat.cast_nonneg d)).trans (le_max_right _ _)) (by positivity)
              _ = B0 * C ^ (q' + 1) := by rw [pow_succ]; ring
  exact ⟨hf.1.comp hΦ_cd hΦ_maps, fun q σ hqr hσk z hz ↦ (hind q hqr 0 σ Fin.elim0 (by omega)
    (by simp [uCount]) (by simpa [uCount] using hσk) z hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1 hqr) hB0)⟩

/-! ### Section 2: Definability, Cell Decomposition, and 1D Scaling Helpers -/

/-- Iterated derivative of a univariate function composed with an affine map `v ↦ a + (b - a) *
v`. -/
theorem iteratedDeriv_comp_affine {r : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (r : WithTop ℕ∞) g (Ioo (0 : ℝ) 1)) {a c : ℝ} :
    ∀ q : ℕ, q ≤ r → ∀ v : ℝ, a + c * v ∈ Ioo (0 : ℝ) 1 →
      iteratedDeriv q (fun s : ℝ ↦ g (a + c * s)) v = c ^ q * iteratedDeriv q g (a + c * v)
  | 0, _, _, _ => by simp
  | q + 1, hqr, v, hv => by
      have hev : (fun s : ℝ ↦ iteratedDeriv q (fun t : ℝ ↦ g (a + c * t)) s) =ᶠ[𝓝 v]
          fun s : ℝ ↦ c ^ q * iteratedDeriv q g (a + c * s) := Filter.eventually_of_mem
        ((isOpen_Ioo.preimage (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds
          hv) fun s hs ↦ iteratedDeriv_comp_affine hg q (Nat.le_of_succ_le hqr) s hs
      have hcd_q : ContDiffAt ℝ 1 (iteratedDeriv q g) (a + c * v) := by
        rw [show iteratedDeriv q g = fun x ↦ iteratedFDeriv ℝ q g x (fun _ ↦ 1) from
          funext fun _ ↦ iteratedDeriv_eq_iteratedFDeriv]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q ↦ ℝ) ℝ
          (fun _ ↦ 1)).contDiff.contDiffAt.comp (a + c * v) ((hg.contDiffAt
            (isOpen_Ioo.mem_nhds hv)).iteratedFDeriv_right (m := 1)
            (by exact_mod_cast (by omega : 1 + q ≤ r)))
      have hd_g : HasDerivAt (iteratedDeriv q g) (iteratedDeriv (q + 1) g (a + c * v))
          (a + c * v) := by
        rw [iteratedDeriv_succ]; exact (hcd_q.differentiableAt one_ne_zero).hasDerivAt
      have hd_aff : HasDerivAt (fun s : ℝ ↦ a + c * s) c v := by
        simpa using ((hasDerivAt_id v).const_mul c).const_add a
      have hd_comp : HasDerivAt (fun s : ℝ ↦ c ^ q * iteratedDeriv q g (a + c * s))
          (c ^ q * (iteratedDeriv (q + 1) g (a + c * v) * c)) v :=
        (hd_g.comp v hd_aff).const_mul (c ^ q)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd_comp.deriv, pow_succ]; ring

/-- Univariate `iteratedDeriv` bound extracted from a 1D `IsSmoothBoundedParam r 1`
parameterization. -/
theorem abs_iteratedDeriv_le_of_isSmoothBoundedParam_one {r n : ℕ}
    {φ : (Fin 1 → ℝ) → (Fin n → ℝ)} (hφ : IsSmoothBoundedParam r 1 φ)
    {q : ℕ} (hqr : q ≤ r) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (i : Fin n) :
    |iteratedDeriv q (fun s : ℝ ↦ φ (fun _ ↦ s) i) v| ≤ 1 := by
  have h1 := iterPartial_all_last_eq_iteratedDeriv (d := 0) (r := r) (q := q)
    (fun _ : Fin q ↦ Fin.last 0) (f := fun t ↦ φ t i) hqr (fun _ ↦ rfl)
    (contDiffOn_pi.mp (isSmoothBoundedParam_iff.mp hφ).1 i) Fin.elim0 (by simp) v hv
  have hsnoc_eq : ∀ s : ℝ, Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) s = fun _ ↦ s :=
    fun s ↦ funext fun k ↦ by have hk : k = Fin.last 0 := by ext; omega
                              rw [hk, Fin.snoc_last]
  simp only [hsnoc_eq] at h1; rw [← h1]
  exact abs_iterPartial_le_of_isSmoothBoundedParam hφ hqr (fun _ ↦ Fin.last 0)
    (mem_posUnitCube_iff.mpr fun _ ↦ hv) i

/-- Uniform horizontal partial-derivative bound for `g ∘ (θ, id)` deduced from greedy Gram–Schmidt
selection. -/
theorem abs_partialDeriv_comp_phi_le_of_greedy {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {g : (Fin (d + 1) → ℝ) → ℝ} (hg : ContDiffOn ℝ 1 g (posUnitCube (d + 1)))
    (hg_v : ∀ y ∈ posUnitCube (d + 1), |partialDeriv (Fin.last d) g y| ≤ M)
    {θ : (Fin d → ℝ) → (Fin d → ℝ)} (hθ : ContDiffOn ℝ 1 θ (posUnitCube d))
    (hθ_maps : MapsTo θ (posUnitCube d) (posUnitCube d)) {v_sel : Fin d → (Fin d → ℝ) → ℝ}
    (hv_cd : ∀ s : Fin d, ContDiffOn ℝ 1 (v_sel s) (posUnitCube d))
    (hv_maps : ∀ s : Fin d, MapsTo (v_sel s) (posUnitCube d) (Ioo (0 : ℝ) 1))
    (hv_bd : ∀ s : Fin d, ∀ u ∈ posUnitCube d, ∀ p : Fin d, |partialDeriv p (v_sel s) u| ≤ 1)
    (hg_sel_bd : ∀ s : Fin d, ∀ u ∈ posUnitCube d, ∀ p : Fin d,
      |partialDeriv p (fun t ↦ g (Fin.snoc (θ t) (v_sel s t))) u| ≤ 2 * M + 2)
    (hgreedy : ∀ u ∈ posUnitCube d, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ z : Fin d → ℝ,
      |∑ a : Fin d, partialDeriv a.castSucc g (Fin.snoc (θ u) v) * z a| ≤
        (3 : ℝ) ^ d * ∑ s : Fin d,
          |∑ a : Fin d, partialDeriv a.castSucc g (Fin.snoc (θ u) (v_sel s u)) * z a|)
    (p : Fin d) {z : Fin (d + 1) → ℝ} (hz : z ∈ posUnitCube (d + 1)) :
    |partialDeriv p.castSucc (fun y ↦ g (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) z| ≤
      (3 : ℝ) ^ d * (d : ℝ) * (3 * M + 2) := by
  let u := Fin.init z; let v := z (Fin.last d)
  have hu := init_mem_posUnitCube hz; have hv := (mem_posUnitCube_iff.mp hz) (Fin.last d)
  rw [partialDeriv_comp_phi_castSucc hg hθ hθ_maps p hz]
  refine (hgreedy u hu v hv (fun a ↦ partialDeriv p (fun t ↦ θ t a) u)).trans ?_
  calc _ ≤ (3 : ℝ) ^ d * ∑ _s : Fin d, (3 * M + 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ by
          have hch := partialDeriv_comp_theta_vsel hg hθ hθ_maps (hv_cd s) (hv_maps s) p hu
          have h2 : |partialDeriv (Fin.last d) g (Fin.snoc (θ u) (v_sel s u)) *
              partialDeriv p (v_sel s) u| ≤ M := by
            rw [abs_mul]; exact (mul_le_mul (hg_v _ (snoc_mem_posUnitCube (hθ_maps hu)
              (hv_maps s hu))) (hv_bd s u hu p) (abs_nonneg _) hM).trans_eq (mul_one M)
          rw [show (∑ a : Fin d, partialDeriv a.castSucc g (Fin.snoc (θ u) (v_sel s u)) *
              partialDeriv p (fun t ↦ θ t a) u) =
              partialDeriv p (fun t ↦ g (Fin.snoc (θ t) (v_sel s t))) u -
              partialDeriv (Fin.last d) g (Fin.snoc (θ u) (v_sel s u)) *
                partialDeriv p (v_sel s) u by linarith]
          exact (abs_sub _ _).trans (by linarith [hg_sel_bd s u hu p, h2])) (by positivity)
    _ = (3 : ℝ) ^ d * (d : ℝ) * (3 * M + 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


end PaperLib.Real
