module

public import PaperLib.Analysis.Calculus.WhitneyEven.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Local Euclidean Whitney Umbrella Normal Form

Local smooth classification of generic corank-$1$ singularities
$f : \mathbb{R}^n \to \mathbb{R}^{2n - 1}$ ($n \ge 2$) via the canonical Whitney umbrella model
$W_n(x_0, x_1, \dots, x_{n-1}) = (x_0^2, x_0 x_1, \dots, x_0 x_{n-1}, x_1, \dots, x_{n-1})$.

## Main declarations

- `whitneyUmbrellaModel`: canonical Whitney umbrella model map
  $\mathbb{R}^n \to \mathbb{R}^{2n - 1}$.
- `IsWhitneyUmbrellaPoint`: local $C^\infty$ equivalence to `whitneyUmbrellaModel n` at a point.
- `isWhitneyUmbrellaPoint_iff`: intrinsic first- and second-order rank/transversality
  characterization of Whitney umbrella points for $n \ge 2$.
- `isWhitneyUmbrellaPoint_whitneyUmbrellaModel_two`, `not_isWhitneyUmbrellaPoint_cubic_two`:
  concrete positive and negative witnesses at $n = 2$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

private lemma hasDerivAt_prod_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (y : E) : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, (0 : E)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t y)

private def prodTriangularEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (L : E →L[ℝ] ℝ) : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
  ContinuousLinearEquiv.equivOfInverse
    (((a • ContinuousLinearMap.fst ℝ ℝ E) + L.comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
      (ContinuousLinearMap.snd ℝ ℝ E))
    (((a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ E - L.comp (ContinuousLinearMap.snd ℝ ℝ E)))).prod
      (ContinuousLinearMap.snd ℝ ℝ E))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [inv_mul_cancel_left₀ ha])
    (fun ⟨_, _⟩ ↦ by ext <;> simp [mul_inv_cancel_left₀ ha])

/-- The canonical Whitney umbrella model map `ℝ^n → ℝ^(2n - 1)`, given by
`x ↦ (x₀², x₀ x₁, …, x₀ x_{n-1}, x₁, …, x_{n-1})`. -/
def whitneyUmbrellaModel (n : ℕ) (x : Fin n → ℝ) : Fin (2 * n - 1) → ℝ := fun i ↦
  if h0 : i.1 = 0 then x ⟨0, by omega⟩ ^ 2
  else if h1 : i.1 < n then x ⟨0, by omega⟩ * x ⟨i.1, h1⟩
  else x ⟨i.1 - n + 1, by omega⟩

/-- Definitional expansion of `whitneyUmbrellaModel`. -/
theorem whitneyUmbrellaModel_def (n : ℕ) (x : Fin n → ℝ) (i : Fin (2 * n - 1)) :
    whitneyUmbrellaModel n x i =
      if h0 : i.1 = 0 then x ⟨0, by omega⟩ ^ 2
      else if h1 : i.1 < n then x ⟨0, by omega⟩ * x ⟨i.1, h1⟩
      else x ⟨i.1 - n + 1, by omega⟩ := rfl

/-- The zeroth coordinate of `whitneyUmbrellaModel` is `(x 0) ^ 2`. -/
@[simp]
theorem whitneyUmbrellaModel_apply_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    whitneyUmbrellaModel n x ⟨0, by omega⟩ = x ⟨0, hn⟩ ^ 2 := by
  simp [whitneyUmbrellaModel]

/-- The middle coordinates `1 .. n - 1` of `whitneyUmbrellaModel` are `x 0 * x (j + 1)`. -/
@[simp]
theorem whitneyUmbrellaModel_apply_mid {n : ℕ} (x : Fin n → ℝ) (j : Fin (n - 1)) :
    whitneyUmbrellaModel n x ⟨j.1 + 1, by have := j.isLt; omega⟩ =
      x ⟨0, by have := j.isLt; omega⟩ * x ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  simp [whitneyUmbrellaModel, show j.1 + 1 < n by have := j.isLt; omega]

/-- The tail coordinates `n .. 2n - 2` of `whitneyUmbrellaModel` are `x (j + 1)`. -/
@[simp]
theorem whitneyUmbrellaModel_apply_tail {n : ℕ} (x : Fin n → ℝ) (j : Fin (n - 1)) :
    whitneyUmbrellaModel n x ⟨n + j.1, by have := j.isLt; omega⟩ =
      x ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  simp only [whitneyUmbrellaModel, show n + j.1 ≠ 0 by have := j.isLt; omega,
    show ¬ n + j.1 < n by omega, ↓reduceDIte]
  exact congrArg x (Fin.ext (by dsimp; omega))

/-- The Whitney umbrella model maps the origin to the origin. -/
@[simp]
theorem whitneyUmbrellaModel_zero (n : ℕ) : whitneyUmbrellaModel n 0 = 0 := by
  ext i; by_cases h0 : i.1 = 0
  · simp [whitneyUmbrellaModel, h0]
  · by_cases h1 : i.1 < n <;> simp [whitneyUmbrellaModel, h0, h1]

private abbrev coord (m : ℕ) (i : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i

/-- The Whitney umbrella model map is globally smooth. -/
theorem contDiff_whitneyUmbrellaModel (n : ℕ) : ContDiff ℝ ∞ (whitneyUmbrellaModel n) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases h0 : i.1 = 0
  · simp only [whitneyUmbrellaModel, h0, ↓reduceDIte]; exact (coord n ⟨0, by omega⟩).contDiff.pow 2
  · by_cases h1 : i.1 < n
    · simp only [whitneyUmbrellaModel, h0, h1, ↓reduceDIte]
      exact (coord n ⟨0, by omega⟩).contDiff.mul (coord n ⟨i.1, h1⟩).contDiff
    · simp only [whitneyUmbrellaModel, h0, h1, ↓reduceDIte]
      exact (coord n ⟨i.1 - n + 1, by omega⟩).contDiff

/-- A smooth map `f : ℝ^n → ℝ^(2n - 1)` has a **Whitney umbrella point** at `x₀` if there exist
local $C^\infty$ diffeomorphisms `φ` near `x₀` (`φ x₀ = 0`) and `τ` near `f x₀` (`τ (f x₀) = 0`)
bringing `f` into the canonical model `whitneyUmbrellaModel n` on a neighborhood of `0`. -/
def IsWhitneyUmbrellaPoint {n : ℕ} (f : (Fin n → ℝ) → (Fin (2 * n - 1) → ℝ))
    (x₀ : Fin n → ℝ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (τ : OpenPartialHomeomorph (Fin (2 * n - 1) → ℝ) (Fin (2 * n - 1) → ℝ)),
    x₀ ∈ φ.source ∧ φ x₀ = 0 ∧
    ContDiffAt ℝ ∞ φ x₀ ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
    f x₀ ∈ τ.source ∧ τ (f x₀) = 0 ∧
    ContDiffAt ℝ ∞ τ (f x₀) ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
    ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), τ (f (φ.symm x)) = whitneyUmbrellaModel n x

/-- Definitional unfolding of `IsWhitneyUmbrellaPoint`. -/
theorem isWhitneyUmbrellaPoint_def {n : ℕ} (f : (Fin n → ℝ) → (Fin (2 * n - 1) → ℝ))
    (x₀ : Fin n → ℝ) :
    IsWhitneyUmbrellaPoint f x₀ ↔
      ∃ (φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
        (τ : OpenPartialHomeomorph (Fin (2 * n - 1) → ℝ) (Fin (2 * n - 1) → ℝ)),
        x₀ ∈ φ.source ∧ φ x₀ = 0 ∧
        ContDiffAt ℝ ∞ φ x₀ ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
        f x₀ ∈ τ.source ∧ τ (f x₀) = 0 ∧
        ContDiffAt ℝ ∞ τ (f x₀) ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
        ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), τ (f (φ.symm x)) = whitneyUmbrellaModel n x :=
  Iff.rfl

/-- The canonical Whitney umbrella model has a Whitney umbrella point at the origin. -/
theorem isWhitneyUmbrellaPoint_whitneyUmbrellaModel_zero (n : ℕ) :
    IsWhitneyUmbrellaPoint (whitneyUmbrellaModel n) 0 :=
  ⟨OpenPartialHomeomorph.refl _, OpenPartialHomeomorph.refl _, mem_univ _, rfl,
    contDiffAt_id, contDiffAt_id, mem_univ _, whitneyUmbrellaModel_zero n,
    contDiffAt_id, contDiffAt_id, Eventually.of_forall fun _ ↦ rfl⟩

/-! #### Local Diffeomorphism Helpers and Invariance -/

private def IsSmoothEquivAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x₀ : X) (g : X → Y) : Prop :=
  ∃ (φ : OpenPartialHomeomorph X X) (τ : OpenPartialHomeomorph Y Y),
    x₀ ∈ φ.source ∧ φ x₀ = 0 ∧ ContDiffAt ℝ ∞ φ x₀ ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
    f x₀ ∈ τ.source ∧ τ (f x₀) = 0 ∧ ContDiffAt ℝ ∞ τ (f x₀) ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
    ∀ᶠ x in 𝓝 (0 : X), τ (f (φ.symm x)) = g x

private lemma IsSmoothEquivAt.trans {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g m : X → Y} {x₀ : X}
    (h1 : IsSmoothEquivAt f x₀ g) (h2 : IsSmoothEquivAt g 0 m) : IsSmoothEquivAt f x₀ m := by
  obtain ⟨φ, τ, hφs, hφ0, hφ, hφi, hτs, hτ0, hτ, hτi, hfg⟩ := h1
  obtain ⟨φ₁, τ₁, hφ₁s, hφ₁0, hφ₁, hφ₁i, hτ₁s, hτ₁0, hτ₁, hτ₁i, hgm⟩ := h2
  have hφi0 : φ.symm 0 = x₀ := by simpa [hφ0] using φ.left_inv hφs
  have hG0 : g 0 = 0 := by rw [← hfg.self_of_nhds, hφi0, hτ0]
  rw [hG0] at hτ₁s hτ₁0 hτ₁
  have hφ₁i0 : φ₁.symm 0 = 0 := by simpa [hφ₁0] using φ₁.left_inv hφ₁s
  have hτ₁i0 : τ₁.symm 0 = 0 := by simpa [hτ₁0] using τ₁.left_inv hτ₁s
  have ht : Tendsto φ₁.symm (𝓝 (0 : X)) (𝓝 0) := by simpa [hφ₁i0] using hφ₁i.continuousAt.tendsto
  refine ⟨φ.trans φ₁, τ.trans τ₁, ⟨hφs, by simpa [hφ0] using hφ₁s⟩, by simp [hφ0, hφ₁0],
    (by simpa [hφ0] using hφ₁ : ContDiffAt ℝ ∞ φ₁ (φ x₀)).comp x₀ hφ,
    (by simpa [hφ₁i0] using hφi : ContDiffAt ℝ ∞ φ.symm (φ₁.symm 0)).comp 0 hφ₁i,
    ⟨hτs, by simpa [hτ0] using hτ₁s⟩, by simp [hτ0, hτ₁0],
    (by simpa [hτ0] using hτ₁ : ContDiffAt ℝ ∞ τ₁ (τ (f x₀))).comp (f x₀) hτ,
    (by simpa [hτ₁i0] using hτi : ContDiffAt ℝ ∞ τ.symm (τ₁.symm 0)).comp 0 hτ₁i, ?_⟩
  filter_upwards [hgm, ht.eventually hfg] with x hx1 hx2
  simpa [OpenPartialHomeomorph.trans_apply, hx2] using hx1

private lemma isSmoothEquivAt_of_fwd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    {F G : X → Y} {Φ : X → X} {T : Y → Y} {eX : X ≃L[ℝ] X} {eY : Y ≃L[ℝ] Y}
    (hF0 : F 0 = 0) (hΦ : ContDiffAt ℝ ∞ Φ 0) (hΦ0 : Φ 0 = 0)
    (hΦ' : HasFDerivAt Φ (eX : X →L[ℝ] X) 0)
    (hT : ContDiffAt ℝ ∞ T 0) (hT0 : T 0 = 0) (hT' : HasFDerivAt T (eY : Y →L[ℝ] Y) 0)
    (heq : ∀ᶠ x in 𝓝 (0 : X), T (F x) = G (Φ x)) : IsSmoothEquivAt F 0 G := by
  let φ := hΦ.toOpenPartialHomeomorph Φ hΦ' (by simp)
  let τ := hT.toOpenPartialHomeomorph T hT' (by simp)
  have hφs : (0 : X) ∈ φ.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' (by simp)
  have hφi : ContDiffAt ℝ ∞ φ.symm 0 := by rw [← hΦ0]; exact hΦ.to_localInverse hΦ' (by simp)
  have hφi0 : φ.symm 0 = 0 := by simpa [φ, hΦ0] using φ.left_inv hφs
  have ht : Tendsto φ.symm (𝓝 (0 : X)) (𝓝 0) := by simpa [hφi0] using hφi.continuousAt.tendsto
  refine ⟨φ, τ, hφs, hΦ0, hΦ, hφi,
    hF0.symm ▸ hT.mem_toOpenPartialHomeomorph_source hT' (by simp), by simp [hF0, τ, hT0],
    hF0.symm ▸ hT, by rw [← hT0]; exact hT.to_localInverse hT' (by simp), ?_⟩
  filter_upwards [φ.open_target.mem_nhds (hΦ0 ▸ φ.map_source hφs), ht.eventually heq] with s hs hEq
  have hrinv : Φ (φ.symm s) = s := φ.right_inv hs
  change T (F (φ.symm s)) = G s; rw [hEq, hrinv]

private lemma isSmoothEquivAt_of_inv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    {F : X → Y} {Φ : X → X} {T : Y → Y} {eX : X ≃L[ℝ] X} {eY : Y ≃L[ℝ] Y}
    (hF0 : F 0 = 0) (hΦ : ContDiffAt ℝ ∞ Φ 0) (hΦ0 : Φ 0 = 0)
    (hΦ' : HasFDerivAt Φ (eX : X →L[ℝ] X) 0)
    (hT : ContDiffAt ℝ ∞ T 0) (hT0 : T 0 = 0) (hT' : HasFDerivAt T (eY : Y →L[ℝ] Y) 0) :
    IsSmoothEquivAt F 0 (fun x ↦ T (F (Φ x))) := by
  let φ := (hΦ.toOpenPartialHomeomorph Φ hΦ' (by simp)).symm
  let τ := hT.toOpenPartialHomeomorph T hT' (by simp)
  exact ⟨φ, τ, by rw [← hΦ0]; exact hΦ.image_mem_toOpenPartialHomeomorph_target hΦ' (by simp),
    by conv_lhs => rw [← hΦ0]; exact hΦ.localInverse_apply_image hΦ' (by simp),
    by rw [← hΦ0]; exact hΦ.to_localInverse hΦ' (by simp), hΦ,
    hF0.symm ▸ hT.mem_toOpenPartialHomeomorph_source hT' (by simp), by simp [hF0, τ, hT0],
    hF0.symm ▸ hT, by rw [← hT0]; exact hT.to_localInverse hT' (by simp),
    Eventually.of_forall fun _ ↦ rfl⟩

private lemma localDiffeo_fderiv_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : OpenPartialHomeomorph E E) {a b : E} (ha : a ∈ φ.source) (hab : φ a = b)
    (hφ : ContDiffAt ℝ ∞ φ a) (hφi : ContDiffAt ℝ ∞ φ.symm b) :
    ∃ e : E ≃L[ℝ] E,
      HasFDerivAt φ (e : E →L[ℝ] E) a ∧ HasFDerivAt φ.symm (e.symm : E →L[ℝ] E) b := by
  have hd1 := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hd2 := (hφi.differentiableAt (by simp)).hasFDerivAt
  have hba : φ.symm b = a := by simpa [hab] using φ.left_inv ha
  have hc1 := ((by rwa [hab] : HasFDerivAt φ.symm (fderiv ℝ φ.symm b) (φ a)).comp a hd1).unique
    ((hasFDerivAt_id a).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_source.mem_nhds ha) fun _ hx ↦ φ.left_inv hx))
  have hc2 := ((by rwa [hba] : HasFDerivAt φ (fderiv ℝ φ a) (φ.symm b)).comp b hd2).unique
    ((hasFDerivAt_id b).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_target.mem_nhds (hab ▸ φ.map_source ha))
        fun _ hy ↦ φ.right_inv hy))
  exact ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ φ a) (fderiv ℝ φ.symm b)
    (fun x ↦ congrArg (fun L : E →L[ℝ] E ↦ L x) hc1)
    (fun y ↦ congrArg (fun L : E →L[ℝ] E ↦ L y) hc2), hd1, hd2⟩

private lemma fderiv_directional_comp_localDiffeo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀)
    (φ : OpenPartialHomeomorph E E) (τ : OpenPartialHomeomorph F F)
    (hφs : x₀ ∈ φ.source) (hφ0 : φ x₀ = 0) (hφ : ContDiffAt ℝ ∞ φ x₀)
    (hφi : ContDiffAt ℝ ∞ φ.symm 0)
    (hτs : f x₀ ∈ τ.source) (hτ0 : τ (f x₀) = 0) (hτ : ContDiffAt ℝ ∞ τ (f x₀))
    (hτi : ContDiffAt ℝ ∞ τ.symm 0)
    (hfg : g =ᶠ[𝓝 (0 : E)] fun x ↦ τ (f (φ.symm x))) {v : E} (hv : fderiv ℝ f x₀ v = 0) :
    let u : E := fderiv ℝ φ x₀ v
    fderiv ℝ g 0 = (fderiv ℝ τ (f x₀)).comp ((fderiv ℝ f x₀).comp (fderiv ℝ φ.symm 0)) ∧
    fderiv ℝ g 0 u = 0 ∧
    ∀ h : E,
      fderiv ℝ (fun x ↦ fderiv ℝ g x u) 0 h =
        fderiv ℝ τ (f x₀) (fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀ (fderiv ℝ φ.symm 0 h)) +
        fderiv ℝ τ (f x₀) (fderiv ℝ f x₀ (fderiv ℝ (fun x ↦ fderiv ℝ φ.symm x u) 0 h)) := by
  intro u
  obtain ⟨eφ, heφ, heφi⟩ := localDiffeo_fderiv_equiv φ hφs hφ0 hφ hφi
  obtain ⟨-, -, -⟩ := localDiffeo_fderiv_equiv τ hτs hτ0 hτ hτi
  have hφi0 : φ.symm 0 = x₀ := by simpa [hφ0] using φ.left_inv hφs
  have htφ : Tendsto φ.symm (𝓝 (0 : E)) (𝓝 x₀) := by simpa [hφi0] using hφi.continuousAt.tendsto
  have hdg_ev : ∀ᶠ x in 𝓝 (0 : E), fderiv ℝ g x =
      (fderiv ℝ τ (f (φ.symm x))).comp ((fderiv ℝ f (φ.symm x)).comp (fderiv ℝ φ.symm x)) := by
    filter_upwards [hfg.fderiv (𝕜 := ℝ),
      htφ.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      (hf.continuousAt.tendsto.comp htφ).eventually
        ((hτ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      (hφi.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with x hgx hfx hτx hφix
    rw [hgx]
    exact ((hτx.differentiableAt (by simp)).hasFDerivAt.comp x
      ((hfx.differentiableAt (by simp)).hasFDerivAt.comp x
        (hφix.differentiableAt (by simp)).hasFDerivAt)).fderiv
  have hdg0 : fderiv ℝ g 0 =
      (fderiv ℝ τ (f x₀)).comp ((fderiv ℝ f x₀).comp (fderiv ℝ φ.symm 0)) := by
    simpa [hφi0] using hdg_ev.self_of_nhds
  have hu_map : fderiv ℝ φ.symm 0 u = v := by
    change fderiv ℝ φ.symm 0 (fderiv ℝ φ x₀ v) = v
    rw [heφ.fderiv, heφi.fderiv]; exact eφ.symm_apply_apply v
  refine ⟨hdg0, by simp [hdg0, hu_map, hv], fun h ↦ ?_⟩
  let P : E → F →L[ℝ] F := fun x ↦ fderiv ℝ τ (f (φ.symm x))
  let R : E → E →L[ℝ] F := fun x ↦ fderiv ℝ f (φ.symm x)
  let S : E → E := fun x ↦ fderiv ℝ φ.symm x u
  have hfφ : ContDiffAt ℝ ∞ (fun x ↦ f (φ.symm x)) 0 :=
    (by simpa [hφi0] using hf : ContDiffAt ℝ ∞ f (φ.symm 0)).comp 0 hφi
  have hP_cd : ContDiffAt ℝ ∞ P 0 :=
    (by simpa [hφi0] using hτ.fderiv_right (m := ∞) (by simp) :
      ContDiffAt ℝ ∞ (fderiv ℝ τ) (f (φ.symm 0))).comp 0 hfφ
  have hR_cd : ContDiffAt ℝ ∞ R 0 :=
    (by simpa [hφi0] using hf.fderiv_right (m := ∞) (by simp) :
      ContDiffAt ℝ ∞ (fderiv ℝ f) (φ.symm 0)).comp 0 hφi
  have hS_cd : ContDiffAt ℝ ∞ S 0 :=
    (hφi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hPQ_hd := (hP_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    ((hR_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hS_cd.differentiableAt (by simp)).hasFDerivAt)
  have hev_gu : (fun x ↦ fderiv ℝ g x u) =ᶠ[𝓝 (0 : E)] fun x ↦ P x (R x (S x)) :=
    hdg_ev.mono fun x hx ↦ by simp [hx, P, R, S]
  rw [hev_gu.fderiv_eq, hPQ_hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    P, R, S, hφi0, hu_map, hv, map_zero, add_zero]
  have hRf : (fderiv ℝ R 0 h) v = fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀ (fderiv ℝ φ.symm 0 h) := by
    have hfd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun x ↦ fderiv ℝ f x v) ((fderiv ℝ (fderiv ℝ f) x₀).flip v) x₀ := by
      simpa using hfd.clm_apply (hasFDerivAt_const v x₀)
    have h2 : HasFDerivAt R ((fderiv ℝ (fderiv ℝ f) x₀).comp (fderiv ℝ φ.symm 0)) 0 :=
      (by simpa [hφi0] using hfd :
        HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x₀) (φ.symm 0)).comp 0
        (hφi.differentiableAt (by simp)).hasFDerivAt
    rw [h2.fderiv, h1.fderiv]; simp
  rw [hRf, map_add, add_comm]

private lemma whitneyCond_iff_of_smoothEquiv {n : ℕ}
    {f g : (Fin n → ℝ) → (Fin (2 * n - 1) → ℝ)} {x₀ : Fin n → ℝ}
    (hf : ContDiffAt ℝ ∞ f x₀) (heq : IsSmoothEquivAt f x₀ g) :
    (Module.finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap) = n - 1 ∧
      ∀ v ∈ LinearMap.ker (fderiv ℝ f x₀).toLinearMap, v ≠ 0 →
        LinearMap.range (fderiv ℝ f x₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀).toLinearMap = ⊤) ↔
    (Module.finrank ℝ (LinearMap.range (fderiv ℝ g 0).toLinearMap) = n - 1 ∧
      ∀ u ∈ LinearMap.ker (fderiv ℝ g 0).toLinearMap, u ≠ 0 →
        LinearMap.range (fderiv ℝ g 0).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (fun x ↦ fderiv ℝ g x u) 0).toLinearMap = ⊤) := by
  obtain ⟨φ, τ, hφs, hφ0, hφ, hφi, hτs, hτ0, hτ, hτi, hfg0⟩ := heq
  have hfg : g =ᶠ[𝓝 (0 : Fin n → ℝ)] fun x ↦ τ (f (φ.symm x)) := EventuallyEq.symm hfg0
  obtain ⟨eφ, heφ, heφi⟩ := localDiffeo_fderiv_equiv φ hφs hφ0 hφ hφi
  obtain ⟨eτ, heτ, -⟩ := localDiffeo_fderiv_equiv τ hτs hτ0 hτ hτi
  have hdg0 : fderiv ℝ g 0 =
      (eτ : _ →L[ℝ] _).comp ((fderiv ℝ f x₀).comp (eφ.symm : _ →L[ℝ] _)) := by
    have h0 := (fderiv_directional_comp_localDiffeo hf φ τ hφs hφ0 hφ hφi hτs hτ0 hτ hτi hfg
      (v := 0) (map_zero _)).1
    rwa [heτ.fderiv, heφi.fderiv] at h0
  have hrange : LinearMap.range (fderiv ℝ g 0).toLinearMap =
      (LinearMap.range (fderiv ℝ f x₀).toLinearMap).map eτ.toLinearEquiv.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, hdg0,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fderiv ℝ f x₀ (eφ.symm x), ⟨eφ.symm x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨eφ x, by simpa using hy⟩⟩
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ g 0).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap) := by
    rw [hrange, LinearEquiv.finrank_map_eq]
  have hsup : ∀ v : Fin n → ℝ, fderiv ℝ f x₀ v = 0 →
      LinearMap.range (fderiv ℝ g 0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (fun x ↦ fderiv ℝ g x (eφ v)) 0).toLinearMap =
      (LinearMap.range (fderiv ℝ f x₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀).toLinearMap).map
        eτ.toLinearEquiv.toLinearMap := fun v hv ↦ by
    have hdir :=
      (fderiv_directional_comp_localDiffeo hf φ τ hφs hφ0 hφ hφi hτs hτ0 hτ hτi hfg hv).2.2
    rw [heφ.fderiv, heφi.fderiv, heτ.fderiv] at hdir
    simp only [ContinuousLinearEquiv.coe_coe] at hdir
    rw [Submodule.map_sup, ← hrange]; apply le_antisymm
    · refine sup_le le_sup_left ?_; rintro _ ⟨h, rfl⟩
      change fderiv ℝ (fun x ↦ fderiv ℝ g x (eφ v)) 0 h ∈ _; rw [hdir h]
      exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨_, ⟨eφ.symm h, rfl⟩, rfl⟩)
        (Submodule.mem_sup_left (hrange.symm ▸ ⟨_, ⟨_, rfl⟩, rfl⟩))
    · refine sup_le le_sup_left ?_; rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      change eτ (fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀ h) ∈ _
      rw [show eτ (fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀ h) =
          fderiv ℝ (fun x ↦ fderiv ℝ g x (eφ v)) 0 (eφ h) -
            eτ (fderiv ℝ f x₀ (fderiv ℝ (fun x ↦ fderiv ℝ φ.symm x (eφ v)) 0 (eφ h))) by
              rw [hdir (eφ h), eφ.symm_apply_apply, add_sub_cancel_right]]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨eφ h, rfl⟩)
        (Submodule.mem_sup_left (hrange.symm ▸ ⟨_, ⟨_, rfl⟩, rfl⟩))
  constructor
  · rintro ⟨hr, h2⟩; refine ⟨hrank.trans hr, fun u hu hu0 ↦ ?_⟩
    have hv : fderiv ℝ f x₀ (eφ.symm u) = 0 := eτ.injective (by simpa [hdg0] using hu)
    have hsp := hsup (eφ.symm u) hv; rw [eφ.apply_symm_apply] at hsp
    rw [hsp, h2 (eφ.symm u) hv (by simpa using hu0), Submodule.map_top]
    exact LinearMap.range_eq_top.mpr eτ.surjective
  · rintro ⟨hr, h2⟩; refine ⟨hrank.symm.trans hr, fun v hv hv0 ↦ ?_⟩
    have hv' : fderiv ℝ f x₀ v = 0 := LinearMap.mem_ker.mp hv
    have hu : fderiv ℝ g 0 (eφ v) = 0 := by
      rw [hdg0]; change eτ (fderiv ℝ f x₀ (eφ.symm (eφ v))) = 0
      rw [eφ.symm_apply_apply, hv', map_zero]
    have htop := h2 (eφ v) hu (by simpa using hv0); rw [hsup v hv'] at htop
    ext y; simp only [Submodule.mem_top, iff_true]
    obtain ⟨w, hw, hwy⟩ := Submodule.mem_map.mp (htop.symm ▸ Submodule.mem_top : eτ y ∈ _)
    rwa [← eτ.injective hwy]

/-! #### Product-Coordinate Equivalence and Canonical Model Verification -/

private def splitFin (n : ℕ) (hn : 0 < n) : (Fin n → ℝ) ≃L[ℝ] ℝ × (Fin (n - 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x ⟨0, hn⟩, fun j ↦ x ⟨j.1 + 1, by omega⟩)
      invFun := fun p i ↦ if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ Prod.ext rfl rfl
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases h : i.1 = 0
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext h.symm)
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp) }

private def splitTarget (n : ℕ) (hn : 1 ≤ n) :
    (Fin (2 * n - 1) → ℝ) ≃L[ℝ] ℝ × (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦
        (z ⟨0, by omega⟩, fun j ↦ z ⟨j.1 + 1, by omega⟩, fun j ↦ z ⟨n + j.1, by omega⟩)
      invFun := fun q i ↦
        if h0 : i.1 = 0 then q.1
        else if h1 : i.1 < n then q.2.1 ⟨i.1 - 1, by omega⟩
        else q.2.2 ⟨i.1 - n, by omega⟩
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl rfl)
      map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl rfl)
      left_inv := fun z ↦ funext fun i ↦ by
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte]; exact congrArg z (Fin.ext h0.symm)
        · by_cases h1 : i.1 < n
          · simp only [h0, h1, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
          · simp only [h0, h1, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨_, _, zt⟩ ↦ Prod.ext (by simp) (Prod.ext
        (funext fun j ↦ by simp [show j.1 + 1 < n by omega])
        (funext fun j ↦ by
          simp only [show n + j.1 ≠ 0 by omega, show ¬ n + j.1 < n by omega, ↓reduceDIte]
          exact congrArg zt (Fin.ext (by dsimp; omega)))) }

private def umbrellaProd (E : Type*) [MulAction ℝ E] (p : ℝ × E) : ℝ × E × E :=
  (p.1 ^ 2, p.1 • p.2, p.2)

private lemma splitTarget_whitneyUmbrellaModel {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ × (Fin (n - 1) → ℝ)) :
    splitTarget n hn (whitneyUmbrellaModel n ((splitFin n (by omega)).symm p)) =
      umbrellaProd _ p :=
  Prod.ext (by
      dsimp [splitTarget, splitFin, umbrellaProd]; rw [whitneyUmbrellaModel_apply_zero (by omega)]
      simp)
    (Prod.ext (funext fun j ↦ by
      dsimp [splitTarget, splitFin, umbrellaProd]; rw [whitneyUmbrellaModel_apply_mid]; simp)
      (funext fun j ↦ by
        dsimp [splitTarget, splitFin, umbrellaProd]; rw [whitneyUmbrellaModel_apply_tail]; simp))

private lemma whitneyCond_whitneyUmbrellaModel {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap) = n - 1 ∧
    ∀ v ∈ LinearMap.ker (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap, v ≠ 0 →
      LinearMap.range (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (fun x ↦ fderiv ℝ (whitneyUmbrellaModel n) x v) 0).toLinearMap =
          ⊤ := by
  let sp := splitFin n (by omega); let st := splitTarget n (by omega); let E := Fin (n - 1) → ℝ
  have hcomp : whitneyUmbrellaModel n = fun x ↦ st.symm (umbrellaProd E (sp x)) := funext fun x ↦ by
    have h1 := congrArg st.symm (splitTarget_whitneyUmbrellaModel (by omega) (sp x))
    rw [st.symm_apply_apply, sp.symm_apply_apply] at h1; exact h1
  have hU_fd : ∀ p : ℝ × E, HasFDerivAt (umbrellaProd E)
      (((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ E).prod
        ((((ContinuousLinearMap.fst ℝ ℝ E).smulRight p.2 +
          p.1 • ContinuousLinearMap.snd ℝ ℝ E)).prod (ContinuousLinearMap.snd ℝ ℝ E))) p :=
    fun p ↦ by
      have h1 : HasFDerivAt (fun q : ℝ × E ↦ q.1 ^ 2)
          ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ E) p := by
        convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := p)).pow 2 using 1
        apply ContinuousLinearMap.ext; rintro ⟨dt, _⟩; simp [mul_comm]
      have h2 : HasFDerivAt (fun q : ℝ × E ↦ q.1 • q.2)
          ((ContinuousLinearMap.fst ℝ ℝ E).smulRight p.2 +
            p.1 • ContinuousLinearMap.snd ℝ ℝ E) p := by
        convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := p)).smul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E) (p := p)) using 1
        apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp [add_comm]
      exact h1.prodMk (h2.prodMk hasFDerivAt_snd)
  have hW_fd : ∀ x, fderiv ℝ (whitneyUmbrellaModel n) x =
      st.symm.toContinuousLinearMap.comp
        ((((2 * (sp x).1) • ContinuousLinearMap.fst ℝ ℝ E).prod
          (((ContinuousLinearMap.fst ℝ ℝ E).smulRight (sp x).2 +
            (sp x).1 • ContinuousLinearMap.snd ℝ ℝ E).prod
            (ContinuousLinearMap.snd ℝ ℝ E))).comp sp.toContinuousLinearMap) := fun x ↦ by
    rw [hcomp]; exact (st.symm.hasFDerivAt.comp x ((hU_fd (sp x)).comp x sp.hasFDerivAt)).fderiv
  have hker : LinearMap.ker (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap =
      Submodule.span ℝ {sp.symm (1, 0)} := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change fderiv ℝ (whitneyUmbrellaModel n) 0 v = 0 ↔ _; rw [hW_fd 0]
    refine ⟨fun hv ↦ ?_, by rintro ⟨c, rfl⟩; simp⟩
    have h0 : ((0 : ℝ), (0 : E), (sp v).2) = 0 := st.symm.injective (by simpa using hv)
    exact ⟨(sp v).1, sp.injective (Prod.ext (by simp)
      (by simp [show (sp v).2 = 0 from congrArg (fun q ↦ q.2.2) h0]))⟩
  have hrank :
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap) =
        n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap
    have hkd : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (whitneyUmbrellaModel n) 0).toLinearMap) =
        1 := by
      rw [hker]; exact finrank_span_singleton (K := ℝ) fun h ↦ by
        have := congrArg (fun x ↦ (sp x).1) h; simp at this
    have : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    omega
  refine ⟨hrank, fun v hv hv0 ↦ ?_⟩
  rw [hker, Submodule.mem_span_singleton] at hv; obtain ⟨c, rfl⟩ := hv
  have hc : c ≠ 0 := fun h ↦ hv0 (by simp [h])
  let D : (Fin n → ℝ) →L[ℝ] (Fin (2 * n - 1) → ℝ) :=
    st.symm.toContinuousLinearMap.comp
      ((((2 * c) • ContinuousLinearMap.fst ℝ ℝ E).prod
        ((c • ContinuousLinearMap.snd ℝ ℝ E).prod 0)).comp sp.toContinuousLinearMap)
  have hD : (fun x ↦ fderiv ℝ (whitneyUmbrellaModel n) x (c • sp.symm (1, 0))) = D :=
    funext fun x ↦ by
      rw [hW_fd x]; simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        ContinuousLinearMap.smulRight_apply, zero_apply, smul_eq_mul, mul_one, smul_zero, add_zero]
      rw [← map_smul]; congr 1
      exact Prod.ext (by change c * (2 * (sp x).1) = 2 * c * (sp x).1; ring)
        (Prod.ext (by change c • (1 • (sp x).2) = c • (sp x).2; simp [one_smul])
          (by change c • (0 : E) = 0; simp))
  rw [hD, D.fderiv]; ext y; simp only [Submodule.mem_top, iff_true]
  let a := sp.symm (0, (st y).2.2); let b := sp.symm ((2 * c)⁻¹ * (st y).1, c⁻¹ • (st y).2.1)
  have hy : y = fderiv ℝ (whitneyUmbrellaModel n) 0 a + D b := by
    apply st.injective; rw [map_add, hW_fd 0]
    exact Prod.ext (by simp [D, a, b]; field_simp)
      (Prod.ext (by simp [D, a, b, smul_smul, mul_inv_cancel₀ hc]) (by simp [D, a, b]))
  rw [hy]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨a, rfl⟩) (Submodule.mem_sup_right ⟨b, rfl⟩)

/-! #### Four-Step Reduction in Product Coordinates -/

private lemma exists_even_odd_decomp_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ × E → E} (hg : ContDiffAt ℝ ∞ g 0) :
    ∃ p q : ℝ × E → E, ContDiffAt ℝ ∞ p 0 ∧ ContDiffAt ℝ ∞ q 0 ∧
      ∀ᶠ s : ℝ × E in 𝓝 0, g s = p (s.1 ^ 2, s.2) + s.1 • q (s.1 ^ 2, s.2) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  choose pk qk hp hq heq using fun k ↦ exists_contDiffAt_even_odd_decomp
    (((coord _ k).comp e.toContinuousLinearMap).contDiff.contDiffAt.comp 0 hg)
  refine ⟨fun s ↦ e.symm (fun k ↦ pk k s), fun s ↦ e.symm (fun k ↦ qk k s),
    e.symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr hp),
    e.symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr hq), ?_⟩
  filter_upwards [Filter.eventually_all.mpr heq] with s hs
  apply e.injective; ext k; simpa [map_add, map_smul] using hs k

private def pairCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × E × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))

private def quadTargetEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (Dp : (ℝ × E) →L[ℝ] E) (vq : E) :
    (ℝ × E × E) ≃L[ℝ] (ℝ × E × E) :=
  let tailInv : (ℝ × E × E) →L[ℝ] E :=
    a⁻¹ • ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)) -
      (ContinuousLinearMap.fst ℝ ℝ (E × E)).smulRight vq)
  let fwd : (ℝ × E × E) →L[ℝ] (ℝ × E × E) :=
    (ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
      ((((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) -
        Dp.comp (pairCLM E)).prod
        ((ContinuousLinearMap.fst ℝ ℝ (E × E)).smulRight vq +
          a • (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))))
  let inv : (ℝ × E × E) →L[ℝ] (ℝ × E × E) :=
    (ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
      ((((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) +
        Dp.comp ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod tailInv)).prod tailInv)
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun ⟨z0, z1, z2⟩ ↦ by
      have ht : tailInv (fwd (z0, z1, z2)) = z2 := by
        simp only [tailInv, fwd, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', add_apply, ContinuousLinearMap.smulRight_apply]
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
      refine Prod.ext rfl (Prod.ext ?_ ht)
      simp only [inv, ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ht]
      simp only [fwd, ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', pairCLM]; abel)
    (fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by
      simp only [fwd, inv, ContinuousLinearMap.prod_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, pairCLM]; abel) (by
      simp only [fwd, inv, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', tailInv, sub_apply]
      rw [smul_smul, mul_inv_cancel₀ ha, one_smul, add_sub_cancel])))

private def morseTargetEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : σ * σ = 1) (L : E →L[ℝ] ℝ) : (ℝ × E × E) ≃L[ℝ] (ℝ × E × E) :=
  let snd2 : (ℝ × E × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))
  ContinuousLinearEquiv.equivOfInverse
    ((σ • (ContinuousLinearMap.fst ℝ ℝ (E × E) - L.comp snd2)).prod
      (ContinuousLinearMap.snd ℝ ℝ (E × E)))
    ((σ • ContinuousLinearMap.fst ℝ ℝ (E × E) + L.comp snd2).prod
      (ContinuousLinearMap.snd ℝ ℝ (E × E)))
    (fun ⟨z0, _, z2⟩ ↦ Prod.ext (by
      simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, snd2]
      calc σ * (σ * (z0 - L z2)) + L z2 = (σ * σ) * (z0 - L z2) + L z2 := by ring
        _ = z0 := by rw [hσ]; ring) (Prod.ext rfl rfl))
    (fun ⟨w0, _, w2⟩ ↦ Prod.ext (by
      simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
        ContinuousLinearMap.coe_fst', add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, snd2]
      calc σ * (σ * w0 + L w2 - L w2) = (σ * σ) * w0 := by ring
        _ = w0 := by rw [hσ, one_mul]) (Prod.ext rfl rfl))

private lemma isProdUmbrella_of_quad_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : ℝ × E → ℝ × E × E} {a : ℝ} (ha : a ≠ 0)
    (hH : ContDiffAt ℝ ∞ H 0) (hH0 : H 0 = 0)
    (hH1 : ∀ᶠ w : ℝ × E in 𝓝 0, (H w).1 = w.1 ^ 2)
    (hH3 : ∀ᶠ w : ℝ × E in 𝓝 0, (H w).2.2 = w.2)
    (hg_d0 : deriv (fun u : ℝ ↦ (H (u, 0)).2.1) 0 = 0)
    (hdg : fderiv ℝ (fun y : E ↦ deriv (fun u : ℝ ↦ (H (u, y)).2.1) 0) 0 =
      a • ContinuousLinearMap.id ℝ E) :
    IsSmoothEquivAt H 0 (umbrellaProd E) := by
  let g : ℝ × E → E := fun w ↦ (H w).2.1
  obtain ⟨p, q, hp_cd, hq_cd, hgpq⟩ :=
    exists_even_odd_decomp_vec (contDiffAt_fst.comp 0 (contDiffAt_snd.comp 0 hH))
  have hp0 : p 0 = 0 := by
    have h0 := hgpq.self_of_nhds
    simp only [Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, zero_smul, add_zero] at h0
    change p (0, 0) = 0; rw [← h0]; simp [hH0]
  have hq_eq_deriv : (fun y : E ↦ q (0, y)) =ᶠ[𝓝 0] fun y ↦ deriv (fun u : ℝ ↦ g (u, y)) 0 := by
    have ht0 : Tendsto (fun y : E ↦ ((0 : ℝ), y)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).continuousAt (x := (0 : E)) |>.tendsto
    have hslice : ∀ᶠ y : E in 𝓝 0,
        (fun u : ℝ ↦ g (u, y)) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ p (u ^ 2, y) + u • q (u ^ 2, y) := by
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hgpq
      filter_upwards [hV] with y hy; filter_upwards [hU] with u hu; exact hUV ⟨hu, hy⟩
    filter_upwards [hslice,
      ht0.eventually ((hp_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      ht0.eventually ((hq_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with
        y hy hp1 hq1
    have hpath0 : HasDerivAt (fun u : ℝ ↦ (u ^ 2, y)) (0, 0) 0 := by
      have h : HasDerivAt (fun u : ℝ ↦ (u ^ 2, y)) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1), (0 : E)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
      simpa using h
    have hp1' : HasFDerivAt p (fderiv ℝ p (0, y)) ((0 : ℝ) ^ 2, y) := by
      simpa using (hp1.differentiableAt (by simp)).hasFDerivAt
    have hq1' : HasFDerivAt q (fderiv ℝ q (0, y)) ((0 : ℝ) ^ 2, y) := by
      simpa using (hq1.differentiableAt (by simp)).hasFDerivAt
    have hdp : HasDerivAt (fun u : ℝ ↦ p (u ^ 2, y)) 0 0 := by
      have h := hp1'.comp_hasDerivAt 0 hpath0; rw [← Prod.zero_eq_mk, map_zero] at h; exact h
    have hdq : HasDerivAt (fun u : ℝ ↦ u • q (u ^ 2, y)) (q (0, y)) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).fun_smul (hq1'.comp_hasDerivAt 0 hpath0)
      simp only [Function.comp_apply, id_eq, ← Prod.zero_eq_mk, map_zero, zero_smul, one_smul,
        zero_add, zero_pow two_ne_zero] at h
      exact h
    rw [hy.deriv_eq]; simpa using (hdp.fun_add hdq).deriv.symm
  have hq0 : q 0 = 0 := hq_eq_deriv.self_of_nhds.trans hg_d0
  have hq_inr : (fderiv ℝ q 0).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      a • ContinuousLinearMap.id ℝ E :=
    (((hq_cd.differentiableAt (by simp)).hasFDerivAt.comp 0
      ((hasFDerivAt_const (0 : ℝ) (0 : E)).prodMk (hasFDerivAt_id 0))).fderiv).symm.trans
      (hq_eq_deriv.fderiv_eq.trans hdg)
  let Φ₃ : ℝ × E → ℝ × E := fun s ↦ (s.1, q (s.1 ^ 2, s.2))
  have hΦ₃_cd : ContDiffAt ℝ ∞ Φ₃ 0 := contDiffAt_fst.prodMk
    ((by simpa [Prod.zero_eq_mk] using hq_cd :
      ContDiffAt ℝ ∞ q (((0 : ℝ × E).1 ^ 2), (0 : ℝ × E).2)).comp
      (0 : ℝ × E) ((contDiffAt_fst.pow 2).prodMk contDiffAt_snd))
  let eΦ₃ : (ℝ × E) ≃L[ℝ] (ℝ × E) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ E).prod (a • ContinuousLinearMap.snd ℝ ℝ E))
    ((ContinuousLinearMap.fst ℝ ℝ E).prod (a⁻¹ • ContinuousLinearMap.snd ℝ ℝ E))
    (fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [smul_smul, inv_mul_cancel₀ ha]))
    (fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [smul_smul, mul_inv_cancel₀ ha]))
  have hΦ₃' : HasFDerivAt Φ₃ (eΦ₃ : _ →L[ℝ] _) 0 := by
    have hsq : HasFDerivAt (fun s : ℝ × E ↦ s.1 ^ 2) (0 : (ℝ × E) →L[ℝ] ℝ) (0 : ℝ × E) := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := (0 : ℝ × E))).pow 2
    have hq_comp := HasFDerivAt.comp (0 : ℝ × E) (g := q) (f := fun s : ℝ × E ↦ (s.1 ^ 2, s.2))
      (by simpa [Prod.zero_eq_mk] using (hq_cd.differentiableAt (by simp)).hasFDerivAt :
        HasFDerivAt q (fderiv ℝ q 0) ((0 : ℝ) ^ 2, (0 : E)))
      (hsq.prodMk hasFDerivAt_snd)
    have hL : (ContinuousLinearMap.fst ℝ ℝ E).prod
        ((fderiv ℝ q 0).comp ((0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E))) =
        (eΦ₃ : (ℝ × E) →L[ℝ] (ℝ × E)) := by
      apply ContinuousLinearMap.ext; rintro ⟨_, dy⟩
      exact Prod.ext rfl (by simpa [eΦ₃] using congrArg (fun L : E →L[ℝ] E ↦ L dy) hq_inr)
    exact hL ▸ hasFDerivAt_fst.prodMk hq_comp
  let τ₃_fun : ℝ × E × E → ℝ × E × E := fun z ↦ (z.1, z.2.1 - p (z.1, z.2.2), q (z.1, z.2.2))
  have hτ₃_cd : ContDiffAt ℝ ∞ τ₃_fun 0 :=
    contDiffAt_fst.prodMk (((contDiffAt_fst.comp 0 contDiffAt_snd).sub
      ((by simpa using hp_cd : ContDiffAt ℝ ∞ p (pairCLM E 0)).comp 0
        (pairCLM E).contDiff.contDiffAt)).prodMk
      ((by simpa using hq_cd : ContDiffAt ℝ ∞ q (pairCLM E 0)).comp 0
        (pairCLM E).contDiff.contDiffAt))
  let vq : E := fderiv ℝ q 0 (1, 0)
  have hτ₃' : HasFDerivAt τ₃_fun (quadTargetEquiv ha (fderiv ℝ p 0) vq : _ →L[ℝ] _) 0 := by
    have hp_fd := (by simpa using (hp_cd.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt p (fderiv ℝ p 0) (pairCLM E 0)).comp 0 (pairCLM E).hasFDerivAt
    have hq_fd := (by simpa using (hq_cd.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt q (fderiv ℝ q 0) (pairCLM E 0)).comp 0 (pairCLM E).hasFDerivAt
    have hq_eq : (fderiv ℝ q 0).comp (pairCLM E) =
        (ContinuousLinearMap.fst ℝ ℝ (E × E)).smulRight vq +
          a • (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)) := by
      apply ContinuousLinearMap.ext; rintro ⟨z0, _, z2⟩
      simp only [ContinuousLinearMap.comp_apply, pairCLM, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        show (z0, z2) = z0 • ((1 : ℝ), (0 : E)) + (0, z2) from Prod.ext (by simp) (by simp),
        map_add, map_smul, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, vq]
      congr 1; simpa using congrArg (fun L : E →L[ℝ] E ↦ L z2) hq_inr
    exact hasFDerivAt_fst.prodMk
      (((hasFDerivAt_fst.comp 0 hasFDerivAt_snd).sub hp_fd).prodMk (hq_eq ▸ hq_fd))
  refine isSmoothEquivAt_of_fwd hH0 hΦ₃_cd
    (Prod.ext rfl (by simpa [Φ₃, ← Prod.zero_eq_mk] using hq0))
    hΦ₃' hτ₃_cd (by simp [τ₃_fun, ← Prod.zero_eq_mk, hp0, hq0]) hτ₃' ?_
  filter_upwards [hH1, hH3, hgpq] with w hw1 hw3 hw2
  simp only [τ₃_fun, hw1, hw3, show (H w).2.1 = p (w.1 ^ 2, w.2) + w.1 • q (w.1 ^ 2, w.2) from hw2,
    add_sub_cancel_left, Φ₃, umbrellaProd]

private lemma morse_mixed_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × E → ℝ × E × E} {α : ℝ × E → ℝ} (hG_cd : ContDiffAt ℝ ∞ G 0)
    (hG_d0 : fderiv ℝ G 0 (1, 0) = 0)
    (hG_d2 : ∀ h : ℝ × E, (fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) 0 h).2.1 = h.2)
    (hα_cd : ContDiffAt ℝ ∞ α (0, 0)) (hα0 : α (0, 0) = 0) :
    deriv (fun u : ℝ ↦ (G (α (u, 0), 0)).2.1) 0 = 0 ∧
    fderiv ℝ (fun y : E ↦ deriv (fun u : ℝ ↦ (G (α (u, y), y)).2.1) 0) 0 =
      deriv (fun u ↦ α (u, 0)) 0 • ContinuousLinearMap.id ℝ E := by
  let a : ℝ := deriv (fun u ↦ α (u, 0)) 0
  have hα0' : α 0 = 0 := hα0
  have hα_10 : fderiv ℝ α 0 (1, 0) = a :=
    ((hα_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_prod_left 0 (0 : E))).deriv.symm
  have hdu_ev : (fun y : E ↦ deriv (fun u : ℝ ↦ (G (α (u, y), y)).2.1) 0) =ᶠ[𝓝 0]
      fun y ↦ fderiv ℝ α (0, y) (1, 0) • (fderiv ℝ G (α (0, y), y) (1, 0)).2.1 := by
    have ht0 : Tendsto (fun y : E ↦ ((0 : ℝ), y)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).continuousAt (x := (0 : E)) |>.tendsto
    have htα : Tendsto (fun y : E ↦ (α (0, y), y)) (𝓝 0) (𝓝 0) := by
      have h := ((hα_cd.continuousAt.comp_of_eq
        (continuous_const.prodMk continuous_id).continuousAt rfl).prodMk continuousAt_id).tendsto
      simpa only [Function.comp_apply, id_eq, hα0', ← Prod.zero_eq_mk] using h
    filter_upwards [ht0.eventually ((hα_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      htα.eventually ((hG_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y hα1 hG1
    have hα_d := (hα1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_prod_left 0 y)
    have hpath : HasDerivAt (fun u : ℝ ↦ (α (u, y), y))
        (fderiv ℝ α (0, y) (1, 0) • ((1 : ℝ), (0 : E))) 0 := by
      rw [show fderiv ℝ α (0, y) (1, 0) • ((1 : ℝ), (0 : E)) = (fderiv ℝ α (0, y) (1, 0), (0 : E))
        by ext <;> simp]
      exact hα_d.prodMk (hasDerivAt_const (0 : ℝ) y)
    have hG21 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp (G (α (0, y), y))
      hasFDerivAt_snd).comp (α (0, y), y) (hG1.differentiableAt (by simp)).hasFDerivAt
    have hd := (hG21.comp_hasDerivAt 0 hpath).deriv
    change deriv (fun u ↦ (G (α (u, y), y)).2.1) 0 = _ at hd
    rw [map_smul] at hd; exact hd
  refine ⟨by
    have h0 := hdu_ev.self_of_nhds; dsimp only at h0
    rw [h0, hα0, ← Prod.zero_eq_mk, hG_d0]; simp, ?_⟩
  rw [hdu_ev.fderiv_eq]
  have hA_d : HasFDerivAt (fun y : E ↦ (fderiv ℝ G (α (0, y), y) (1, 0)).2.1)
      (ContinuousLinearMap.id ℝ E) 0 := by
    have hinner : HasFDerivAt (fun y : E ↦ (α (0, y), y))
        (((fderiv ℝ α 0).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))).prod
          (ContinuousLinearMap.id ℝ E)) 0 :=
      ((hα_cd.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_const (0 : ℝ) (0 : E)).prodMk (hasFDerivAt_id 0))).prodMk (hasFDerivAt_id 0)
    have hDG : DifferentiableAt ℝ (fun z : ℝ × E ↦ fderiv ℝ G z (1, 0)) 0 :=
      ((hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((1 : ℝ), (0 : E))))).differentiableAt (by simp)
    have houter : HasFDerivAt (fun z ↦ (fderiv ℝ G z (1, 0)).2.1)
        (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))).comp
          (fderiv ℝ (fun z ↦ fderiv ℝ G z (1, 0)) 0)) ((fun y : E ↦ (α (0, y), y)) 0) := by
      change HasFDerivAt _ _ (α (0, 0), 0); rw [hα0, ← Prod.zero_eq_mk]
      exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp (fderiv ℝ G 0 (1, 0))
        hasFDerivAt_snd).comp 0 hDG.hasFDerivAt
    have hL : (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))).comp
        (fderiv ℝ (fun z ↦ fderiv ℝ G z (1, 0)) 0)).comp
          (((fderiv ℝ α 0).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))).prod
            (ContinuousLinearMap.id ℝ E)) = ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext; intro dy; simpa using hG_d2 (fderiv ℝ α 0 (0, dy), dy)
    exact hL ▸ HasFDerivAt.comp (0 : E) (f := fun y : E ↦ (α (0, y), y)) houter hinner
  have hB_d : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ α (0, y) (1, 0)) 0 :=
    (((hα_cd.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((1 : ℝ), (0 : E))))).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hsmul : HasFDerivAt (fun y : E ↦ fderiv ℝ α (0, y) (1, 0) •
      (fderiv ℝ G (α (0, y), y) (1, 0)).2.1) _ 0 := hB_d.hasFDerivAt.smul hA_d
  rw [hsmul.fderiv, show fderiv ℝ α (0, 0) (1, 0) = a from hα_10,
    show (fderiv ℝ G (α (0, 0), 0) (1, 0)).2.1 = 0 by rw [hα0, ← Prod.zero_eq_mk, hG_d0]; rfl,
    ContinuousLinearMap.smulRight_zero, add_zero]

private lemma isProdUmbrella_of_tail_straight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : ℝ × E → ℝ × E × E}
    (hG_cd : ContDiffAt ℝ ∞ G 0) (hG0 : G 0 = 0)
    (hG_tail : ∀ᶠ p : ℝ × E in 𝓝 0, (G p).2.2 = p.2)
    (hG_d0 : fderiv ℝ G 0 (1, 0) = 0)
    (hG_d2 : ∀ h : ℝ × E,
      (fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) 0 h).1 = h.1 ∧
      (fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) 0 h).2.1 = h.2) :
    IsSmoothEquivAt G 0 (umbrellaProd E) := by
  let G₀ : ℝ × E → ℝ := fun p ↦ (G p).1
  have hG₀_cd : ContDiffAt ℝ ∞ G₀ (0, 0) := contDiffAt_fst.comp 0 hG_cd
  have hG₀_d1_ev : (fun t : ℝ ↦ deriv (fun τ ↦ G₀ (τ, 0)) t) =ᶠ[𝓝 0]
      fun t ↦ (fderiv ℝ G (t, 0) (1, 0)).1 := by
    have ht : Tendsto (fun t : ℝ ↦ (t, (0 : E))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk (continuous_const (y := (0 : E)))).continuousAt (x := (0 : ℝ))
        |>.tendsto
    filter_upwards [ht.eventually ((hG_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))]
      with t hGt
    exact (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E × E)).comp (t, (0 : E))
      (hGt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_prod_left t (0 : E))).deriv
  have hG₀1 : deriv (fun t ↦ G₀ (t, 0)) 0 = 0 := by
    have h0 := hG₀_d1_ev.self_of_nhds
    change deriv (fun τ ↦ G₀ (τ, 0)) 0 = (fderiv ℝ G 0 (1, 0)).1 at h0; rw [h0, hG_d0]; rfl
  have hG₀2 : deriv (deriv (fun t ↦ G₀ (t, 0))) 0 ≠ 0 := by
    rw [hG₀_d1_ev.deriv_eq]
    have hDG : DifferentiableAt ℝ (fun p : ℝ × E ↦ fderiv ℝ G p (1, 0)) 0 :=
      ((hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((1 : ℝ), (0 : E))))).differentiableAt (by simp)
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E × E)).comp (0 : ℝ × E)
      hDG.hasFDerivAt).comp_hasDerivAt 0 (hasDerivAt_prod_left 0 (0 : E))
    have hval : deriv (fun t ↦ (fderiv ℝ G (t, 0) (1, 0)).1) 0 = 1 :=
      hd.deriv.trans (hG_d2 (1, 0)).1
    rw [hval]; exact one_ne_zero
  obtain ⟨α, c, σ, hα_cd, hα0, hα_deriv, hc_cd, hc0, hσ_mem, hα_eq⟩ :=
    exists_parametric_morse_1d hG₀_cd (show (G 0).1 = 0 by rw [hG0]; rfl) hG₀1 hG₀2
  have hσ_sq : σ * σ = 1 := by rcases hσ_mem with rfl | rfl <;> norm_num
  let Φ₂ : ℝ × E → ℝ × E := fun p ↦ (α p, p.2)
  have hΦ₂_cd : ContDiffAt ℝ ∞ Φ₂ 0 := hα_cd.prodMk contDiffAt_snd
  have hΦ₂0 : Φ₂ 0 = 0 := Prod.ext hα0 rfl
  let L_α : E →L[ℝ] ℝ := (fderiv ℝ α 0).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hΦ₂' : HasFDerivAt Φ₂ (prodTriangularEquiv hα_deriv L_α : _ →L[ℝ] _) 0 := by
    have hα_10 : fderiv ℝ α 0 (1, 0) = deriv (fun u ↦ α (u, 0)) 0 :=
      ((hα_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_prod_left 0 (0 : E))).deriv.symm
    have hL : fderiv ℝ α 0 =
        deriv (fun u ↦ α (u, 0)) 0 • ContinuousLinearMap.fst ℝ ℝ E +
          L_α.comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      apply ContinuousLinearMap.ext; rintro ⟨du, dy⟩
      rw [show (du, dy) = du • ((1 : ℝ), (0 : E)) + (0, dy) from Prod.ext (by simp) (by simp),
        map_add, map_smul, hα_10]; simp [L_α, mul_comm]
    exact (hL ▸ (hα_cd.differentiableAt (by simp)).hasFDerivAt).prodMk hasFDerivAt_snd
  let τ₂_fun : ℝ × E × E → ℝ × E × E := fun q ↦ (σ * (q.1 - c q.2.2), q.2.1, q.2.2)
  have hτ₂_cd : ContDiffAt ℝ ∞ τ₂_fun 0 :=
    (contDiffAt_const.mul (contDiffAt_fst.sub
      (hc_cd.comp 0 (contDiffAt_snd.comp 0 contDiffAt_snd)))).prodMk contDiffAt_snd
  have hτ₂_fd : HasFDerivAt τ₂_fun (morseTargetEquiv hσ_sq (fderiv ℝ c 0) : _ →L[ℝ] _) 0 :=
    ((hasFDerivAt_fst.sub ((hc_cd.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_snd.comp 0 hasFDerivAt_snd))).const_smul σ).prodMk hasFDerivAt_snd
  refine IsSmoothEquivAt.trans
    (isSmoothEquivAt_of_inv hG0 hΦ₂_cd hΦ₂0 hΦ₂' hτ₂_cd (by simp [τ₂_fun, hc0]) hτ₂_fd) ?_
  have hH_cd : ContDiffAt ℝ ∞ (fun p ↦ τ₂_fun (G (Φ₂ p))) 0 :=
    (by simpa [hΦ₂0, hG0] using hτ₂_cd : ContDiffAt ℝ ∞ τ₂_fun (G (Φ₂ 0))).comp 0
      ((by simpa [hΦ₂0] using hG_cd : ContDiffAt ℝ ∞ G (Φ₂ 0)).comp 0 hΦ₂_cd)
  have hH3 : ∀ᶠ w : ℝ × E in 𝓝 0, (τ₂_fun (G (Φ₂ w))).2.2 = w.2 :=
    (by simpa [hΦ₂0] using hΦ₂_cd.continuousAt.tendsto : Tendsto Φ₂ (𝓝 0) (𝓝 0)).eventually hG_tail
  have hH1 : ∀ᶠ w : ℝ × E in 𝓝 0, (τ₂_fun (G (Φ₂ w))).1 = w.1 ^ 2 := by
    filter_upwards [hH3, hα_eq] with w hw3 hαw
    simp only [τ₂_fun]
    rw [show (G (Φ₂ w)).2.2 = w.2 from hw3, show (G (Φ₂ w)).1 = c w.2 + σ * w.1 ^ 2 from hαw]
    calc σ * (c w.2 + σ * w.1 ^ 2 - c w.2) = (σ * σ) * w.1 ^ 2 := by ring
      _ = w.1 ^ 2 := by rw [hσ_sq, one_mul]
  obtain ⟨hd0, hdg⟩ := morse_mixed_deriv_eq hG_cd hG_d0 (fun h ↦ (hG_d2 h).2) hα_cd hα0
  exact isProdUmbrella_of_quad_tail hα_deriv hH_cd (by simp [hΦ₂0, hG0, τ₂_fun, hc0])
    hH1 hH3 hd0 hdg

private lemma isProdUmbrella_of_adapted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ × E → ℝ × E × E} (hF : ContDiffAt ℝ ∞ F 0) (hF0 : F 0 = 0)
    (hdF0 : fderiv ℝ F 0 =
      (0 : (ℝ × E) →L[ℝ] ℝ).prod ((0 : (ℝ × E) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ ℝ E)))
    (hd2F : fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) 0 =
      (ContinuousLinearMap.fst ℝ ℝ E).prod ((ContinuousLinearMap.snd ℝ ℝ E).prod 0)) :
    IsSmoothEquivAt F 0 (umbrellaProd E) := by
  let Φ₁ : ℝ × E → ℝ × E := fun p ↦ (p.1, (F p).2.2)
  have hΦ₁_cd : ContDiffAt ℝ ∞ Φ₁ 0 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.comp 0 (contDiffAt_snd.comp 0 hF))
  have hΦ₁0 : Φ₁ 0 = 0 := by simp [Φ₁, hF0]
  have hΦ₁' : HasFDerivAt Φ₁ (ContinuousLinearEquiv.refl ℝ (ℝ × E) : _ →L[ℝ] _) 0 := by
    have hF2 := (hasFDerivAt_snd.comp (F 0) hasFDerivAt_snd).comp 0
      (hF.differentiableAt (by simp)).hasFDerivAt
    have hL : (ContinuousLinearMap.fst ℝ ℝ E).prod
        ((ContinuousLinearMap.snd ℝ E E).comp ((ContinuousLinearMap.snd ℝ ℝ (E × E)).comp
          (fderiv ℝ F 0))) = ContinuousLinearMap.id ℝ (ℝ × E) := by
      apply ContinuousLinearMap.ext; rintro ⟨_, _⟩; simp [hdF0]
    change HasFDerivAt Φ₁ (ContinuousLinearMap.id ℝ (ℝ × E)) 0
    exact hL ▸ hasFDerivAt_fst.prodMk hF2
  let φ₁ := hΦ₁_cd.toOpenPartialHomeomorph Φ₁ hΦ₁' (by simp)
  have hφ₁s : (0 : ℝ × E) ∈ φ₁.source := hΦ₁_cd.mem_toOpenPartialHomeomorph_source hΦ₁' (by simp)
  have hφ₁i : ContDiffAt ℝ ∞ φ₁.symm 0 := by
    rw [← hΦ₁0]; exact hΦ₁_cd.to_localInverse hΦ₁' (by simp)
  let G : ℝ × E → ℝ × E × E := fun p ↦ F (φ₁.symm p)
  refine IsSmoothEquivAt.trans ⟨φ₁, OpenPartialHomeomorph.refl _, hφ₁s, hΦ₁0, hΦ₁_cd, hφ₁i,
    mem_univ _, hF0, contDiffAt_id, contDiffAt_id, Eventually.of_forall fun _ ↦ rfl⟩ ?_
  have hφ₁i0 : φ₁.symm 0 = 0 := by simpa [φ₁, hΦ₁0] using φ₁.left_inv hφ₁s
  have hdirG := fderiv_directional_comp_localDiffeo hF φ₁ (OpenPartialHomeomorph.refl _)
    hφ₁s hΦ₁0 hΦ₁_cd hφ₁i (mem_univ _) hF0 contDiffAt_id contDiffAt_id
    (Eventually.of_forall fun _ ↦ rfl) (v := (1, 0)) (by simp [hdF0])
  have hφ₁_fd : fderiv ℝ φ₁ 0 = ContinuousLinearMap.id ℝ (ℝ × E) := hΦ₁'.fderiv
  have hφ₁i_fd : fderiv ℝ φ₁.symm 0 = ContinuousLinearMap.id ℝ (ℝ × E) :=
    hΦ₁0 ▸ ((hΦ₁_cd.hasStrictFDerivAt hΦ₁' (by simp)).to_localInverse.hasFDerivAt).fderiv
  refine isProdUmbrella_of_tail_straight
    ((by simpa [hφ₁i0] using hF : ContDiffAt ℝ ∞ F (φ₁.symm 0)).comp 0 hφ₁i)
    (by simp [hφ₁i0, hF0])
    (by filter_upwards [φ₁.open_target.mem_nhds (hΦ₁0 ▸ φ₁.map_source hφ₁s)] with p hp
        simpa [φ₁, Φ₁, G] using congrArg Prod.snd (φ₁.right_inv hp))
    (by have h1 := hdirG.2.1; rw [hφ₁_fd] at h1; exact h1) fun h ↦ ?_
  have h1 := hdirG.2.2 h; rw [hφ₁_fd, hφ₁i_fd] at h1
  change fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) 0 h =
    fderiv ℝ id (F 0) (fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) 0 h) +
    fderiv ℝ id (F 0) (fderiv ℝ F 0 (fderiv ℝ (fun p ↦ fderiv ℝ φ₁.symm p (1, 0)) 0 h)) at h1
  rw [fderiv_id, hd2F, hdF0] at h1
  exact ⟨by simpa using congrArg Prod.fst h1, by simpa using congrArg (fun q ↦ q.2.1) h1⟩

/-- **Local Euclidean Whitney Umbrella Normal Form (`Golubitsky1973`, p. 179).**
For `2 ≤ n` and a smooth map `f : ℝ^n → ℝ^(2n - 1)` at `x₀`, `f` is locally smoothly equivalent
to the canonical Whitney umbrella model `whitneyUmbrellaModel n` at `0` if and only if:
1. the differential `fderiv ℝ f x₀` has rank `n - 1` (equivalently, kernel dimension `1`), and
2. for every nonzero `v ∈ ker (fderiv ℝ f x₀)`, the image of `fderiv ℝ f x₀` together with the
   image of the second-order directional derivative `x ↦ fderiv ℝ f x v` at `x₀` spans the entire
   target space `ℝ^(2n - 1)`. -/
theorem isWhitneyUmbrellaPoint_iff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin (2 * n - 1) → ℝ)} {x₀ : Fin n → ℝ}
    (hf : ContDiffAt ℝ ∞ f x₀) :
    IsWhitneyUmbrellaPoint f x₀ ↔
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap) = n - 1 ∧
      ∀ v ∈ LinearMap.ker (fderiv ℝ f x₀).toLinearMap, v ≠ 0 →
        LinearMap.range (fderiv ℝ f x₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (fun x ↦ fderiv ℝ f x v) x₀).toLinearMap = ⊤ := by
  constructor
  · exact fun h ↦ (whitneyCond_iff_of_smoothEquiv hf h).mpr (whitneyCond_whitneyUmbrellaModel hn)
  · rintro ⟨hrank, htrans⟩
    let f₀ : (Fin n → ℝ) → (Fin (2 * n - 1) → ℝ) := fun x ↦ f (x + x₀) - f x₀
    have heq₀ : IsSmoothEquivAt f x₀ f₀ :=
      ⟨(Homeomorph.subRight x₀).toOpenPartialHomeomorph,
        (Homeomorph.subRight (f x₀)).toOpenPartialHomeomorph,
        mem_univ _, sub_self _, contDiffAt_id.sub contDiffAt_const,
        contDiffAt_id.add contDiffAt_const, mem_univ _, sub_self _,
        contDiffAt_id.sub contDiffAt_const, contDiffAt_id.add contDiffAt_const,
        Eventually.of_forall fun _ ↦ rfl⟩
    obtain ⟨hrank0, htrans0⟩ := (whitneyCond_iff_of_smoothEquiv hf heq₀).mp ⟨hrank, htrans⟩
    have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 :=
      ((by simpa using hf : ContDiffAt ℝ ∞ f (0 + x₀)).comp 0
        (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
    have hker_dim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀ 0).toLinearMap) = 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f₀ 0).toLinearMap
      have : Module.finrank ℝ (Fin n → ℝ) = n := by simp
      omega
    obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ : ∃ v₀ ∈ LinearMap.ker (fderiv ℝ f₀ 0).toLinearMap, v₀ ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by
        rw [h, finrank_bot ℝ (Fin n → ℝ)] at hker_dim; omega
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ {v₀})
    have hW_dim : Module.finrank ℝ W = n - 1 := by
      have := Submodule.finrank_add_eq_of_isCompl hW
      have := finrank_span_singleton (K := ℝ) hv₀_ne
      have : Module.finrank ℝ (Fin n → ℝ) = n := by simp
      omega
    let eW : (Fin (n - 1) → ℝ) ≃ₗ[ℝ] W :=
      ((Module.finBasis ℝ W).reindex (finCongr hW_dim)).equivFun.symm
    let A_lin : (ℝ × (Fin (n - 1) → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun p ↦ p.1 • v₀ + (eW p.2 : Fin n → ℝ)
        map_add' := fun _ _ ↦ by simp [add_smul]; abel
        map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul] }
    have hv₀_0 : fderiv ℝ f₀ 0 v₀ = 0 := LinearMap.mem_ker.mp hv₀_ker
    have hA_inj : Function.Injective A_lin := LinearMap.ker_eq_bot.mp <|
      (Submodule.eq_bot_iff _).mpr fun ⟨t, y⟩ hp ↦ by
        have hmem : t • v₀ ∈ Submodule.span ℝ {v₀} ⊓ W :=
          ⟨Submodule.smul_mem _ t (Submodule.subset_span rfl), by
            rw [show t • v₀ = -(eW y : Fin n → ℝ) from eq_neg_of_add_eq_zero_left hp]
            exact W.neg_mem (eW y).2⟩
        rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
        have ht : t = 0 := (smul_eq_zero.mp hmem).resolve_right hv₀_ne
        have hy : y = 0 := eW.injective (Subtype.ext (by simpa [A_lin, ht] using hp))
        exact Prod.ext ht hy
    have hA_bij : Function.Bijective A_lin :=
      ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp; omega)).mp hA_inj⟩
    let A : (ℝ × (Fin (n - 1) → ℝ)) ≃L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.ofBijective A_lin hA_bij).toContinuousLinearEquiv
    have hA10 : A (1, 0) = v₀ := by simp [A, A_lin]
    let D2 := fderiv ℝ (fun x ↦ fderiv ℝ f₀ x v₀) 0
    let B_inv_lin : (ℝ × (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) →ₗ[ℝ] (Fin (2 * n - 1) → ℝ) :=
      { toFun := fun q ↦ D2 (A (q.1, q.2.1)) + fderiv ℝ f₀ 0 (eW q.2.2 : Fin n → ℝ)
        map_add' := fun x y ↦ by
          change D2 (A ((x.1, x.2.1) + (y.1, y.2.1))) +
            fderiv ℝ f₀ 0 (eW (x.2.2 + y.2.2) : Fin n → ℝ) = _
          simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun c x ↦ by
          change D2 (A (c • (x.1, x.2.1))) + fderiv ℝ f₀ 0 (eW (c • x.2.2) : Fin n → ℝ) = _
          rw [map_smul, map_smul, map_smul, Submodule.coe_smul, map_smul, smul_add]; rfl }
    have hB_surj : Function.Surjective B_inv_lin := fun y ↦ by
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hy⟩ := Submodule.mem_sup.mp
        ((htrans0 v₀ hv₀_ker hv₀_ne).symm ▸ Submodule.mem_top : y ∈ _)
      change fderiv ℝ f₀ 0 a + D2 b = y at hy
      refine ⟨((A.symm b).1, (A.symm b).2, (A.symm a).2), ?_⟩
      have ha : fderiv ℝ f₀ 0 a = fderiv ℝ f₀ 0 (eW (A.symm a).2 : Fin n → ℝ) := by
        conv_lhs => rw [← A.apply_symm_apply a]
        change fderiv ℝ f₀ 0 ((A.symm a).1 • v₀ + (eW (A.symm a).2 : Fin n → ℝ)) = _
        rw [map_add, map_smul, hv₀_0, smul_zero, zero_add]
      change D2 (A (A.symm b)) + fderiv ℝ f₀ 0 (eW (A.symm a).2 : Fin n → ℝ) = y
      rw [A.apply_symm_apply, ← ha, add_comm, hy]
    have hB_bij : Function.Bijective B_inv_lin :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp; omega)).mpr hB_surj, hB_surj⟩
    let B : (Fin (2 * n - 1) → ℝ) ≃L[ℝ] (ℝ × (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :=
      (LinearEquiv.ofBijective B_inv_lin hB_bij).symm.toContinuousLinearEquiv
    have hB_cancel : ∀ q, B (B_inv_lin q) = q :=
      (LinearEquiv.ofBijective B_inv_lin hB_bij).symm_apply_apply
    let F : ℝ × (Fin (n - 1) → ℝ) → ℝ × (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) :=
      fun p ↦ B (f₀ (A p))
    have hF_cd : ContDiffAt ℝ ∞ F 0 := B.contDiff.contDiffAt.comp 0
      ((by simpa using hf₀_cd : ContDiffAt ℝ ∞ f₀ (A 0)).comp 0 A.contDiff.contDiffAt)
    have hF0 : F 0 = 0 := by simp [F, f₀]
    have hdF_ev : ∀ᶠ p : ℝ × (Fin (n - 1) → ℝ) in 𝓝 0,
        fderiv ℝ F p = (B : _ →L[ℝ] _).comp ((fderiv ℝ f₀ (A p)).comp (A : _ →L[ℝ] _)) := by
      have ht : Tendsto A (𝓝 (0 : ℝ × (Fin (n - 1) → ℝ))) (𝓝 0) := by
        simpa using A.continuous.continuousAt (x := 0) |>.tendsto
      filter_upwards [ht.eventually ((hf₀_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))]
        with p hfp
      exact (B.hasFDerivAt.comp p ((hfp.differentiableAt (by simp)).hasFDerivAt.comp p
        A.hasFDerivAt)).fderiv
    have hdF0 : fderiv ℝ F 0 =
        (0 : (ℝ × (Fin (n - 1) → ℝ)) →L[ℝ] ℝ).prod
          ((0 : (ℝ × (Fin (n - 1) → ℝ)) →L[ℝ] (Fin (n - 1) → ℝ)).prod
            (ContinuousLinearMap.snd ℝ ℝ (Fin (n - 1) → ℝ))) := by
      apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩
      rw [show fderiv ℝ F 0 = (B : _ →L[ℝ] _).comp ((fderiv ℝ f₀ 0).comp (A : _ →L[ℝ] _)) by
        simpa using hdF_ev.self_of_nhds]
      have harg : fderiv ℝ f₀ 0 (A (dt, dy)) = B_inv_lin (0, 0, dy) := by
        change fderiv ℝ f₀ 0 (dt • v₀ + (eW dy : Fin n → ℝ)) =
          D2 (A (0, 0)) + fderiv ℝ f₀ 0 (eW dy : Fin n → ℝ)
        rw [map_add, map_smul, hv₀_0, smul_zero, zero_add,
          show A (0, 0) = 0 from map_zero A, map_zero, zero_add]
      simpa [harg] using hB_cancel (0, 0, dy)
    have hd2F : fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) 0 =
        (ContinuousLinearMap.fst ℝ ℝ (Fin (n - 1) → ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ (Fin (n - 1) → ℝ)).prod 0) := by
      have hev : (fun p ↦ fderiv ℝ F p (1, 0)) =ᶠ[𝓝 0] fun p ↦ B (fderiv ℝ f₀ (A p) v₀) :=
        hdF_ev.mono fun p hp ↦ by simp [hp, hA10]
      rw [hev.fderiv_eq]
      have hd : HasFDerivAt (fun p ↦ B (fderiv ℝ f₀ (A p) v₀))
          ((B : _ →L[ℝ] _).comp (D2.comp (A : _ →L[ℝ] _))) 0 :=
        B.hasFDerivAt.comp 0
          ((by simpa using (((hf₀_cd.fderiv_right (m := ∞) (by simp)).clm_apply
            contDiffAt_const).differentiableAt (by simp)).hasFDerivAt :
            HasFDerivAt (fun x ↦ fderiv ℝ f₀ x v₀) D2 (A 0)).comp 0 A.hasFDerivAt)
      rw [hd.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩
      have harg : D2 (A (dt, dy)) = B_inv_lin (dt, dy, 0) := by
        change D2 (A (dt, dy)) = D2 (A (dt, dy)) + fderiv ℝ f₀ 0 (eW 0 : Fin n → ℝ); simp
      simpa [harg] using hB_cancel (dt, dy, 0)
    let sp := splitFin n (by omega); let st := splitTarget n (by omega)
    obtain ⟨φp, τp, hφps, hφp0, hφp, hφpi, hτps, hτp0, hτp, hτpi, hFp⟩ :=
      isProdUmbrella_of_adapted hF_cd hF0 hdF0 hd2F
    rw [hF0] at hτps hτp0 hτp
    refine heq₀.trans ⟨(A.symm.toHomeomorph.toOpenPartialHomeomorph.trans φp).trans
        sp.symm.toHomeomorph.toOpenPartialHomeomorph,
      (B.toHomeomorph.toOpenPartialHomeomorph.trans τp).trans
        st.symm.toHomeomorph.toOpenPartialHomeomorph,
      ⟨⟨mem_univ _, by simpa using hφps⟩, mem_univ _⟩, by simp [hφp0],
      sp.symm.contDiff.contDiffAt.comp 0
        ((by simpa using hφp : ContDiffAt ℝ ∞ φp (A.symm 0)).comp 0 A.symm.contDiff.contDiffAt),
      A.contDiff.contDiffAt.comp 0
        ((by simpa using hφpi : ContDiffAt ℝ ∞ φp.symm (sp 0)).comp 0 sp.contDiff.contDiffAt),
      ⟨⟨mem_univ _, by simp [f₀, hτps]⟩, mem_univ _⟩, by simp [f₀, hτp0],
      st.symm.contDiff.contDiffAt.comp (f₀ 0)
        ((by simpa [f₀] using hτp : ContDiffAt ℝ ∞ τp (B (f₀ 0))).comp (f₀ 0)
          B.contDiff.contDiffAt),
      B.symm.contDiff.contDiffAt.comp 0
        ((by simpa using hτpi : ContDiffAt ℝ ∞ τp.symm (st 0)).comp 0 st.contDiff.contDiffAt), ?_⟩
    have ht : Tendsto sp (𝓝 (0 : Fin n → ℝ)) (𝓝 0) := by
      simpa using sp.continuous.continuousAt (x := (0 : Fin n → ℝ)) |>.tendsto
    filter_upwards [ht.eventually hFp] with x hx
    change st.symm (τp (F (φp.symm (sp x)))) = whitneyUmbrellaModel n x
    rw [hx, ← splitTarget_whitneyUmbrellaModel (by omega)]; simp [st, sp]

/-- Positive witness at `n = 2`: the canonical Whitney umbrella `(x₀, x₁) ↦ (x₀², x₀ x₁, x₁)` has
a Whitney umbrella point at the origin. -/
theorem isWhitneyUmbrellaPoint_whitneyUmbrellaModel_two :
    IsWhitneyUmbrellaPoint (whitneyUmbrellaModel 2) 0 :=
  isWhitneyUmbrellaPoint_whitneyUmbrellaModel_zero 2

/-- Negative witness at `n = 2`: the map `(x₀, x₁) ↦ (x₀³, x₀ x₁, x₁)` fails the second-order
transversality criterion at the origin and is therefore not a Whitney umbrella point. -/
theorem not_isWhitneyUmbrellaPoint_cubic_two :
    ¬ IsWhitneyUmbrellaPoint (fun x : Fin 2 → ℝ ↦ ![x 0 ^ 3, x 0 * x 1, x 1]) 0 := by
  let f : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0 ^ 3, x 0 * x 1, x 1]
  have hf_cd : ContDiff ℝ ∞ f := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (coord 2 0).contDiff.pow 3
    · exact (coord 2 0).contDiff.mul (coord 2 1).contDiff
    · exact (coord 2 1).contDiff
  have hfd : ∀ x : Fin 2 → ℝ, fderiv ℝ f x =
      ContinuousLinearMap.pi ![(3 * x 0 ^ 2) • coord 2 0,
        x 1 • coord 2 0 + x 0 • coord 2 1, coord 2 1] := fun x ↦ by
    refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    fin_cases i
    · have hL : ((3 : ℕ) • ((coord 2 0 x) ^ (3 - 1))) • coord 2 0 = (3 * x 0 ^ 2) • coord 2 0 := by
        apply ContinuousLinearMap.ext; intro h; simp [coord]
      exact hL ▸ ((coord 2 0).hasFDerivAt (x := x)).pow 3
    · exact (add_comm _ _ : x 0 • coord 2 1 + x 1 • coord 2 0 = _) ▸
        ((coord 2 0).hasFDerivAt (x := x)).mul ((coord 2 1).hasFDerivAt (x := x))
    · exact (coord 2 1).hasFDerivAt
  rw [isWhitneyUmbrellaPoint_iff (n := 2) le_rfl hf_cd.contDiffAt]; rintro ⟨-, htrans⟩
  let v : Fin 2 → ℝ := ![1, 0]
  have hv_ker : v ∈ LinearMap.ker (fderiv ℝ f 0).toLinearMap := by
    rw [LinearMap.mem_ker]; change fderiv ℝ f 0 v = 0; rw [hfd 0]
    ext i; fin_cases i <;> simp [v, coord]
  have htop := htrans v hv_ker (fun h ↦ by have := congrFun h 0; simp [v] at this)
  have hD2 : fderiv ℝ (fun x ↦ fderiv ℝ f x v) 0 = ContinuousLinearMap.pi ![0, coord 2 1, 0] := by
    refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    rw [show (fun x ↦ fderiv ℝ f x v i) =
        (![fun x ↦ 3 * x 0 ^ 2, fun x ↦ x 1, fun _ ↦ 0] : Fin 3 → (Fin 2 → ℝ) → ℝ) i by
          ext x; rw [hfd x]; fin_cases i <;> simp [v, coord]]
    fin_cases i
    · simpa using (((coord 2 0).hasFDerivAt (x := (0 : Fin 2 → ℝ))).pow 2).const_mul 3
    · exact (coord 2 1).hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hsum⟩ := Submodule.mem_sup.mp
    (htop.symm ▸ Submodule.mem_top : (![1, 0, 0] : Fin 3 → ℝ) ∈ _)
  have h0 := congrFun hsum 0; simp [hfd 0, hD2, coord] at h0

end
