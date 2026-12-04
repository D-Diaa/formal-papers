module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Group.CompleteLattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hamiltonian Cocycle Operations and the Hofer Oscillation Pseudonorm

This module develops the Banyaga--Hofer--Polterovich algebraic cocycle operations for
time-dependent Hamiltonians along families of self-maps, the spatial oscillation calculus, and the
time-integrated Hofer oscillation pseudonorm:

1. **Hamiltonian cocycle operations and Hofer oscillation (`TauCeti.Floer`)**:
   composed Hamiltonians $(H \#_{\psi} G)_t(x) = H_t(x) + G_t(\psi_t(x))$, inverse Hamiltonians
   $(\overline{H}_{\phi})_t(x) = -H_t(\phi_t(x))$, spatial oscillation
   $\mathrm{osc}(f) = \sup f(X) - \inf f(X)$, positive and negative Hofer variations
   $\mathcal{E}^+(H)$ and $\mathcal{E}^-(H)$, and the Hofer oscillation pseudonorm
   $\lVert H \rVert_{\mathrm{H}} = \int_0^1 \mathrm{osc}(H_t)\, dt$.
2. **Group cocycle identities and spatial oscillation calculus**:
   left/right zero units, twisted associativity, left/right inverse cancellation, double inverse,
   and spatial oscillation laws (nonnegativity, constancy criteria, shift/negation/surjection
   invariance, absolute homogeneity, subadditivity).
3. **Hofer pseudonorm calculus and non-vacuous witnesses**:
   $\lVert H \rVert_{\mathrm{H}} = \mathcal{E}^+(H) + \mathcal{E}^-(H) \ge 0$, time-shift
   invariance, inversion symmetry, triangle inequalities along `composeHamiltonian`, and a
   `[Nontrivial]` witness on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `TauCeti.Floer.composeHamiltonian`, `TauCeti.Floer.inverseHamiltonian`: composed and inverse
  time-dependent Hamiltonians.
- `TauCeti.Floer.spatialOscillation`, `TauCeti.Floer.posHoferVar`, `TauCeti.Floer.negHoferVar`,
  `TauCeti.Floer.hoferOscillation`, `TauCeti.Floer.posHoferVar_eq_setIntegral_Icc`,
  `TauCeti.Floer.negHoferVar_eq_setIntegral_Icc`,
  `TauCeti.Floer.hoferOscillation_eq_setIntegral_Icc`: spatial oscillation, positive/negative Hofer
  variations, Hofer oscillation pseudonorm, and `Set.Icc (0 : ℝ) 1` Bochner integral bridges.
- `TauCeti.Floer.zero_composeHamiltonian_id`, `TauCeti.Floer.composeHamiltonian_zero`,
  `TauCeti.Floer.composeHamiltonian_assoc`, `TauCeti.Floer.composeHamiltonian_inverseHamiltonian`,
  `TauCeti.Floer.inverseHamiltonian_composeHamiltonian`: algebraic cocycle identities.
- `TauCeti.Floer.spatialOscillation_nonneg`, `TauCeti.Floer.spatialOscillation_eq_zero_iff`,
  `TauCeti.Floer.spatialOscillation_add_const`, `TauCeti.Floer.spatialOscillation_const_add`,
  `TauCeti.Floer.spatialOscillation_neg`, `TauCeti.Floer.spatialOscillation_smul`,
  `TauCeti.Floer.spatialOscillation_comp_of_surjective`, `TauCeti.Floer.spatialOscillation_add_le`:
  spatial oscillation calculus.
- `TauCeti.Floer.hoferOscillation_eq_posHoferVar_add_negHoferVar`,
  `TauCeti.Floer.hoferOscillation_nonneg`, `TauCeti.Floer.hoferOscillation_add_time`,
  `TauCeti.Floer.posHoferVar_inverseHamiltonian`, `TauCeti.Floer.negHoferVar_inverseHamiltonian`,
  `TauCeti.Floer.hoferOscillation_inverseHamiltonian`,
  `TauCeti.Floer.posHoferVar_composeHamiltonian_le`,
  `TauCeti.Floer.negHoferVar_composeHamiltonian_le`,
  `TauCeti.Floer.hoferOscillation_composeHamiltonian_le`: Hofer pseudonorm calculus.
- `TauCeti.Floer.exists_spatialOscillation_pos_and_eq_zero`: non-vacuous witness on
  $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped Pointwise

/-! ### 1. Hamiltonian Cocycle Operations and Hofer Oscillation -/

namespace TauCeti.Floer

section Definitions

variable {X : Type*}

/-- The **composed Hamiltonian** $(H \#_{\psi} G)_t(x) = H_t(x) + G_t(\psi_t(x))$ of two
time-dependent functions $H, G \colon \mathbb{R} \to X \to \mathbb{R}$ along $\psi$. -/
def composeHamiltonian (ψ : ℝ → X → X) (H G : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  H t x + G t (ψ t x)

/-- Pointwise evaluation of `composeHamiltonian`. -/
@[simp, grind =]
theorem composeHamiltonian_apply (ψ : ℝ → X → X) (H G : ℝ → X → ℝ) (t : ℝ) (x : X) :
    composeHamiltonian ψ H G t x = H t x + G t (ψ t x) := rfl

/-- The **inverse Hamiltonian** $(\overline{H}_{\phi})_t(x) = -H_t(\phi_t(x))$ of $H$ along $\phi$.
-/
def inverseHamiltonian (ϕ : ℝ → X → X) (H : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  -H t (ϕ t x)

/-- Pointwise evaluation of `inverseHamiltonian`. -/
@[simp, grind =]
theorem inverseHamiltonian_apply (ϕ : ℝ → X → X) (H : ℝ → X → ℝ) (t : ℝ) (x : X) :
    inverseHamiltonian ϕ H t x = -H t (ϕ t x) := rfl

/-- The **spatial oscillation** $\mathrm{osc}(f) = \sup f(X) - \inf f(X)$ of $f \colon X \to
\mathbb{R}$, defined via conditional extrema over `Set.range f`. -/
noncomputable def spatialOscillation (f : X → ℝ) : ℝ :=
  sSup (range f) - sInf (range f)

/-- Definitional characterization of `spatialOscillation`. -/
theorem spatialOscillation_def (f : X → ℝ) :
    spatialOscillation f = sSup (range f) - sInf (range f) := rfl

/-- The **positive Hofer variation** $\mathcal{E}^+(H) = \int_0^1 \sup_{x \in X} H_t(x)\, dt$. -/
noncomputable def posHoferVar (H : ℝ → X → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, sSup (range (H t))

/-- Definitional characterization of `posHoferVar`. -/
theorem posHoferVar_def (H : ℝ → X → ℝ) :
    posHoferVar H = ∫ t in (0 : ℝ)..1, sSup (range (H t)) := rfl

/-- The **negative Hofer variation** $\mathcal{E}^-(H) = \int_0^1 (-\inf_{x \in X} H_t(x))\, dt$. -/
noncomputable def negHoferVar (H : ℝ → X → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -sInf (range (H t))

/-- Definitional characterization of `negHoferVar`. -/
theorem negHoferVar_def (H : ℝ → X → ℝ) :
    negHoferVar H = ∫ t in (0 : ℝ)..1, -sInf (range (H t)) := rfl

/-- The **Hofer oscillation pseudonorm** $\lVert H \rVert_{\mathrm{H}} =
\int_0^1 \mathrm{osc}(H_t)\, dt$. -/
noncomputable def hoferOscillation (H : ℝ → X → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, spatialOscillation (H t)

/-- Definitional characterization of `hoferOscillation`. -/
theorem hoferOscillation_def (H : ℝ → X → ℝ) :
    hoferOscillation H = ∫ t in (0 : ℝ)..1, spatialOscillation (H t) := rfl

private lemma intervalIntegral_zero_one_eq_setIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in Icc (0 : ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- Positive Hofer variation written as a Bochner set integral over `Set.Icc (0 : ℝ) 1`. -/
theorem posHoferVar_eq_setIntegral_Icc (H : ℝ → X → ℝ) :
    posHoferVar H = ∫ t in Icc (0 : ℝ) 1, sSup (range (H t)) :=
  intervalIntegral_zero_one_eq_setIntegral_Icc _

/-- Negative Hofer variation written as a Bochner set integral over `Set.Icc (0 : ℝ) 1`. -/
theorem negHoferVar_eq_setIntegral_Icc (H : ℝ → X → ℝ) :
    negHoferVar H = ∫ t in Icc (0 : ℝ) 1, -sInf (range (H t)) :=
  intervalIntegral_zero_one_eq_setIntegral_Icc _

/-- Hofer oscillation pseudonorm written as a Bochner set integral over `Set.Icc (0 : ℝ) 1`. -/
theorem hoferOscillation_eq_setIntegral_Icc (H : ℝ → X → ℝ) :
    hoferOscillation H = ∫ t in Icc (0 : ℝ) 1, spatialOscillation (H t) :=
  intervalIntegral_zero_one_eq_setIntegral_Icc _

/-- Spatial oscillation of a constant function vanishes. -/
@[simp]
theorem spatialOscillation_const (c : ℝ) :
    spatialOscillation (fun _ : X ↦ c) = 0 := by
  by_cases hX : Nonempty X
  · rw [spatialOscillation_def, range_const, csSup_singleton, csInf_singleton, sub_self]
  · have : IsEmpty X := not_nonempty_iff.mp hX
    rw [spatialOscillation_def, range_eq_empty, Real.sSup_empty, Real.sInf_empty, sub_self]

/-- Spatial oscillation of the zero function vanishes. -/
@[simp]
theorem spatialOscillation_zero :
    spatialOscillation (0 : X → ℝ) = 0 :=
  spatialOscillation_const 0

/-- Positive Hofer variation of the zero Hamiltonian vanishes. -/
@[simp]
theorem posHoferVar_zero :
    posHoferVar (0 : ℝ → X → ℝ) = 0 := by
  have h0 : ∀ t : ℝ, sSup (range ((0 : ℝ → X → ℝ) t)) = 0 := fun t ↦ by
    change sSup (range fun _ : X ↦ (0 : ℝ)) = 0
    by_cases hX : Nonempty X
    · rw [range_const, csSup_singleton]
    · have : IsEmpty X := not_nonempty_iff.mp hX
      rw [range_eq_empty, Real.sSup_empty]
  rw [posHoferVar_def]
  simp only [h0, intervalIntegral.integral_zero]

/-- Negative Hofer variation of the zero Hamiltonian vanishes. -/
@[simp]
theorem negHoferVar_zero :
    negHoferVar (0 : ℝ → X → ℝ) = 0 := by
  have h0 : ∀ t : ℝ, sInf (range ((0 : ℝ → X → ℝ) t)) = 0 := fun t ↦ by
    change sInf (range fun _ : X ↦ (0 : ℝ)) = 0
    by_cases hX : Nonempty X
    · rw [range_const, csInf_singleton]
    · have : IsEmpty X := not_nonempty_iff.mp hX
      rw [range_eq_empty, Real.sInf_empty]
  rw [negHoferVar_def]
  simp only [h0, neg_zero, intervalIntegral.integral_zero]

/-- Hofer oscillation of any spatially constant time-dependent function vanishes. -/
@[simp]
theorem hoferOscillation_const_space (c : ℝ → ℝ) :
    hoferOscillation (fun t (_ : X) ↦ c t) = 0 := by
  simp [hoferOscillation_def]

/-- Hofer oscillation of the zero Hamiltonian vanishes. -/
@[simp]
theorem hoferOscillation_zero :
    hoferOscillation (0 : ℝ → X → ℝ) = 0 :=
  hoferOscillation_const_space 0

/-- Positive Hofer variation of a constant Hamiltonian on a nonempty space equals that constant. -/
@[simp]
theorem posHoferVar_const [Nonempty X] (c : ℝ) :
    posHoferVar (fun (_ : ℝ) (_ : X) ↦ c) = c := by
  simp [posHoferVar_def, range_const]

/-- Negative Hofer variation of a constant Hamiltonian on a nonempty space equals its negation. -/
@[simp]
theorem negHoferVar_const [Nonempty X] (c : ℝ) :
    negHoferVar (fun (_ : ℝ) (_ : X) ↦ c) = -c := by
  simp [negHoferVar_def, range_const]

end Definitions

/-! ### 2. Group Cocycle Identities and Spatial Oscillation Calculus -/

section CocycleIdentities

variable {X : Type*}

/-- Left identity law for Hamiltonian composition along the identity map:
$0 \#_{\mathrm{id}} G = G$. -/
@[simp]
theorem zero_composeHamiltonian_id (G : ℝ → X → ℝ) :
    composeHamiltonian (fun _ x ↦ x) 0 G = G := by
  ext t x
  simp

/-- Right identity law for Hamiltonian composition along any family $\psi$: $H \#_{\psi} 0 = H$. -/
@[simp]
theorem composeHamiltonian_zero (ψ : ℝ → X → X) (H : ℝ → X → ℝ) :
    composeHamiltonian ψ H 0 = H := by
  ext t x
  simp

/-- The inverse of the zero Hamiltonian along any family $\phi$ vanishes. -/
@[simp]
theorem inverseHamiltonian_zero (ϕ : ℝ → X → X) :
    inverseHamiltonian ϕ (0 : ℝ → X → ℝ) = 0 := by
  ext t x
  simp

/-- The inverse Hamiltonian along the identity family is $-H$. -/
@[simp]
theorem inverseHamiltonian_id (H : ℝ → X → ℝ) :
    inverseHamiltonian (fun _ x ↦ x) H = -H := by
  ext t x
  simp

/-- Twisted associativity of Hamiltonian composition:
$((H \#_{\psi} G) \#_{\psi' \circ \psi} K)_t(x) = (H \#_{\psi} (G \#_{\psi'} K))_t(x)$. -/
theorem composeHamiltonian_assoc (ψ ψ' : ℝ → X → X) (H G K : ℝ → X → ℝ) :
    composeHamiltonian (fun t x ↦ ψ' t (ψ t x)) (composeHamiltonian ψ H G) K =
      composeHamiltonian ψ H (composeHamiltonian ψ' G K) := by
  ext t x
  simp [add_assoc]

/-- Right inverse cancellation for Hamiltonian composition when $\phi_t \circ \psi_t = \mathrm{id}$:
$(H \#_{\psi} \overline{H}_{\phi})_t(x) = 0$. -/
theorem composeHamiltonian_inverseHamiltonian {ϕ ψ : ℝ → X → X} (H : ℝ → X → ℝ)
    (hinv : ∀ t x, ϕ t (ψ t x) = x) :
    composeHamiltonian ψ H (inverseHamiltonian ϕ H) = 0 := by
  ext t x
  simp [hinv t x]

/-- Left inverse cancellation for Hamiltonian composition along the same family $\phi$:
$(\overline{H}_{\phi} \#_{\phi} H)_t(x) = 0$. -/
@[simp]
theorem inverseHamiltonian_composeHamiltonian (ϕ : ℝ → X → X) (H : ℝ → X → ℝ) :
    composeHamiltonian ϕ (inverseHamiltonian ϕ H) H = 0 := by
  ext t x
  simp

/-- Double inverse identity when $\phi_t \circ \psi_t = \mathrm{id}$:
$\overline{(\overline{H}_{\phi})}_{\psi} = H$. -/
theorem inverseHamiltonian_inverseHamiltonian {ϕ ψ : ℝ → X → X} (H : ℝ → X → ℝ)
    (hinv : ∀ t x, ϕ t (ψ t x) = x) :
    inverseHamiltonian ψ (inverseHamiltonian ϕ H) = H := by
  ext t x
  simp [hinv t x]

end CocycleIdentities

section SpatialBounds

variable {X : Type*}

/-- Every pairwise difference $f(x) - f(y)$ of a bounded function is at most its spatial
oscillation. -/
theorem sub_le_spatialOscillation {f : X → ℝ}
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) (x y : X) :
    f x - f y ≤ spatialOscillation f := by
  have hx : f x ≤ sSup (range f) := le_csSup hba (mem_range_self x)
  have hy : sInf (range f) ≤ f y := csInf_le hbb (mem_range_self y)
  rw [spatialOscillation_def]
  linarith

/-- Every pairwise distance $|f(x) - f(y)|$ of a bounded function is at most its spatial
oscillation. -/
theorem abs_sub_le_spatialOscillation {f : X → ℝ}
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) (x y : X) :
    |f x - f y| ≤ spatialOscillation f := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_spatialOscillation hba hbb x y, sub_le_spatialOscillation hba hbb y x⟩

/-- Precomposing with a surjective map preserves spatial oscillation unconditionally. -/
theorem spatialOscillation_comp_of_surjective {Y : Type*} (f : X → ℝ) {σ : Y → X}
    (hσ : Surjective σ) :
    spatialOscillation (f ∘ σ) = spatialOscillation f := by
  rw [spatialOscillation_def, spatialOscillation_def, range_comp, hσ.range_eq, image_univ]

/-- Negating a function preserves spatial oscillation unconditionally:
$\mathrm{osc}(-f) = \mathrm{osc}(f)$. -/
@[simp]
theorem spatialOscillation_neg (f : X → ℝ) :
    spatialOscillation (-f) = spatialOscillation f := by
  rw [spatialOscillation_def, spatialOscillation_def,
    show range (-f) = -range f by rw [show -f = Neg.neg ∘ f from rfl, range_comp, image_neg_eq_neg],
    Real.sSup_neg, Real.sInf_neg]
  ring

/-- Scaling a function by a real scalar scales its spatial oscillation by $|c|$:
$\mathrm{osc}(c \cdot f) = |c|\, \mathrm{osc}(f)$. -/
theorem spatialOscillation_smul (c : ℝ) (f : X → ℝ) :
    spatialOscillation (fun x ↦ c * f x) = |c| * spatialOscillation f := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  · have hrange : range (fun x ↦ c * f x) = c • range f := by
      ext r
      simp only [mem_range, mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
    rcases le_or_gt 0 c with hc | hc
    · rw [spatialOscillation_def, spatialOscillation_def, hrange,
        Real.sSup_smul_of_nonneg hc, Real.sInf_smul_of_nonneg hc, abs_of_nonneg hc]
      simp [smul_eq_mul, mul_sub]
    · rw [spatialOscillation_def, spatialOscillation_def, hrange,
        Real.sSup_smul_of_nonpos hc.le, Real.sInf_smul_of_nonpos hc.le, abs_of_neg hc]
      simp only [smul_eq_mul]
      ring

end SpatialBounds

section SpatialCalculusNonempty

variable {X : Type*} [Nonempty X]

/-- On a nonempty set $X$, the spatial oscillation of a function bounded above and below is
nonnegative. -/
theorem spatialOscillation_nonneg {f : X → ℝ}
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) :
    0 ≤ spatialOscillation f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa only [sub_self] using sub_le_spatialOscillation hba hbb x₀ x₀

/-- On a nonempty set $X$, a bounded function has zero spatial oscillation if and only if all of
its values agree pairwise. -/
theorem spatialOscillation_eq_zero_iff_forall_eq {f : X → ℝ}
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) :
    spatialOscillation f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0 x y
    have habs := abs_sub_le_spatialOscillation hba hbb x y
    rwa [h0, abs_nonpos_iff, sub_eq_zero] at habs
  · intro hconst
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hfn : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
    rw [hfn, spatialOscillation_const]

/-- On a nonempty set $X$, a bounded function has zero spatial oscillation if and only if it is
constant. -/
theorem spatialOscillation_eq_zero_iff {f : X → ℝ}
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) :
    spatialOscillation f = 0 ↔ ∃ c, ∀ x, f x = c := by
  rw [spatialOscillation_eq_zero_iff_forall_eq hba hbb]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨fun h ↦ ⟨f x₀, fun x ↦ h x x₀⟩, fun ⟨c, hc⟩ x y ↦ (hc x).trans (hc y).symm⟩

/-- Adding a constant on the right leaves spatial oscillation invariant for bounded functions on a
nonempty set. -/
theorem spatialOscillation_add_const {f : X → ℝ} (c : ℝ)
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) :
    spatialOscillation (fun x ↦ f x + c) = spatialOscillation f := by
  change (⨆ x, (f x + c)) - (⨅ x, (f x + c)) = (⨆ x, f x) - (⨅ x, f x)
  rw [← ciSup_add hba c, ← ciInf_add hbb c]
  ring

/-- Adding a constant on the left leaves spatial oscillation invariant for bounded functions on a
nonempty set. -/
theorem spatialOscillation_const_add {f : X → ℝ} (c : ℝ)
    (hba : BddAbove (range f)) (hbb : BddBelow (range f)) :
    spatialOscillation (fun x ↦ c + f x) = spatialOscillation f := by
  change (⨆ x, (c + f x)) - (⨅ x, (c + f x)) = (⨆ x, f x) - (⨅ x, f x)
  rw [← add_ciSup hba c, ← add_ciInf hbb c]
  ring

/-- Subadditivity of spatial oscillation on a nonempty set:
$\mathrm{osc}(f + g) \le \mathrm{osc}(f) + \mathrm{osc}(g)$. -/
theorem spatialOscillation_add_le {f g : X → ℝ}
    (hf_ba : BddAbove (range f)) (hf_bb : BddBelow (range f))
    (hg_ba : BddAbove (range g)) (hg_bb : BddBelow (range g)) :
    spatialOscillation (fun x ↦ f x + g x) ≤ spatialOscillation f + spatialOscillation g := by
  have hsup := ciSup_add_le_ciSup_add_ciSup hf_ba hg_ba
  have hinf := ciInf_add_ciInf_le_ciInf_add hf_bb hg_bb
  change (⨆ x, (f x + g x)) - (⨅ x, (f x + g x)) ≤
    ((⨆ x, f x) - (⨅ x, f x)) + ((⨆ x, g x) - (⨅ x, g x))
  linarith

end SpatialCalculusNonempty

/-! ### 3. Hofer Pseudonorm Triangle, Symmetry, and Normalization Laws -/

section HoferCalculus

variable {X : Type*}

/-- Splitting of the Hofer oscillation pseudonorm into positive and negative Hofer variations:
$\lVert H \rVert_{\mathrm{H}} = \mathcal{E}^+(H) + \mathcal{E}^-(H)$. -/
theorem hoferOscillation_eq_posHoferVar_add_negHoferVar {H : ℝ → X → ℝ}
    (hsup : IntervalIntegrable (fun t ↦ sSup (range (H t))) volume 0 1)
    (hinf : IntervalIntegrable (fun t ↦ sInf (range (H t))) volume 0 1) :
    hoferOscillation H = posHoferVar H + negHoferVar H := by
  rw [hoferOscillation_def, posHoferVar_def, negHoferVar_def]
  have hfn : (fun t ↦ spatialOscillation (H t)) =
      fun t ↦ sSup (range (H t)) - sInf (range (H t)) := rfl
  rw [hfn, intervalIntegral.integral_sub hsup hinf, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- Nonnegativity of the Hofer oscillation pseudonorm on a nonempty set when every time slice on
$[0, 1]$ is bounded above and below. -/
theorem hoferOscillation_nonneg [Nonempty X] {H : ℝ → X → ℝ}
    (hba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (H t)))
    (hbb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (H t))) :
    0 ≤ hoferOscillation H := by
  rw [hoferOscillation_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    spatialOscillation_nonneg (hba t ht) (hbb t ht)

/-- Shifting a Hamiltonian by a function depending only on time leaves the Hofer oscillation
pseudonorm invariant: $\lVert H + c \rVert_{\mathrm{H}} = \lVert H \rVert_{\mathrm{H}}$. -/
theorem hoferOscillation_add_time [Nonempty X] {H : ℝ → X → ℝ} (c : ℝ → ℝ)
    (hba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (H t)))
    (hbb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (H t))) :
    hoferOscillation (fun t x ↦ H t x + c t) = hoferOscillation H := by
  rw [hoferOscillation_def, hoferOscillation_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact spatialOscillation_add_const (c t) (hba t ht) (hbb t ht)

private lemma range_inverseHamiltonian_of_surjective {ϕ : ℝ → X → X} (H : ℝ → X → ℝ) {t : ℝ}
    (hϕ : Surjective (ϕ t)) :
    range (inverseHamiltonian ϕ H t) = -range (H t) := by
  rw [show inverseHamiltonian ϕ H t = Neg.neg ∘ H t ∘ ϕ t from rfl, range_comp, range_comp,
    hϕ.range_eq, image_univ, image_neg_eq_neg]

/-- Positive Hofer variation of the inverse Hamiltonian along slicewise surjective maps equals the
negative Hofer variation of the original Hamiltonian:
$\mathcal{E}^+(\overline{H}_{\phi}) = \mathcal{E}^-(H)$. -/
theorem posHoferVar_inverseHamiltonian {ϕ : ℝ → X → X} (H : ℝ → X → ℝ)
    (hϕ : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (ϕ t)) :
    posHoferVar (inverseHamiltonian ϕ H) = negHoferVar H := by
  rw [posHoferVar_def, negHoferVar_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [range_inverseHamiltonian_of_surjective H (hϕ t ht), Real.sSup_neg]

/-- Negative Hofer variation of the inverse Hamiltonian along slicewise surjective maps equals the
positive Hofer variation of the original Hamiltonian:
$\mathcal{E}^-(\overline{H}_{\phi}) = \mathcal{E}^+(H)$. -/
theorem negHoferVar_inverseHamiltonian {ϕ : ℝ → X → X} (H : ℝ → X → ℝ)
    (hϕ : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (ϕ t)) :
    negHoferVar (inverseHamiltonian ϕ H) = posHoferVar H := by
  rw [negHoferVar_def, posHoferVar_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [range_inverseHamiltonian_of_surjective H (hϕ t ht), Real.sInf_neg, neg_neg]

/-- Inversion symmetry of the Hofer oscillation pseudonorm along slicewise surjective maps:
$\lVert \overline{H}_{\phi} \rVert_{\mathrm{H}} = \lVert H \rVert_{\mathrm{H}}$. -/
theorem hoferOscillation_inverseHamiltonian {ϕ : ℝ → X → X} (H : ℝ → X → ℝ)
    (hϕ : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (ϕ t)) :
    hoferOscillation (inverseHamiltonian ϕ H) = hoferOscillation H := by
  rw [hoferOscillation_def, hoferOscillation_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hfn : inverseHamiltonian ϕ H t = (-H t) ∘ ϕ t := rfl
  rw [hfn, spatialOscillation_comp_of_surjective (-H t) (hϕ t ht), spatialOscillation_neg]

/-- Triangle inequality for the positive Hofer variation along `composeHamiltonian`:
$\mathcal{E}^+(H \#_{\psi} G) \le \mathcal{E}^+(H) + \mathcal{E}^+(G)$. -/
theorem posHoferVar_composeHamiltonian_le [Nonempty X] {ψ : ℝ → X → X} {H G : ℝ → X → ℝ}
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (ψ t))
    (hH_ba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (H t)))
    (hG_ba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (G t)))
    (hHG_int : IntervalIntegrable (fun t ↦ sSup (range (composeHamiltonian ψ H G t))) volume 0 1)
    (hH_int : IntervalIntegrable (fun t ↦ sSup (range (H t))) volume 0 1)
    (hG_int : IntervalIntegrable (fun t ↦ sSup (range (G t))) volume 0 1) :
    posHoferVar (composeHamiltonian ψ H G) ≤ posHoferVar H + posHoferVar G := by
  rw [posHoferVar_def, posHoferVar_def, posHoferVar_def,
    ← intervalIntegral.integral_add hH_int hG_int]
  refine intervalIntegral.integral_mono_on zero_le_one hHG_int (hH_int.add hG_int) fun t ht ↦ ?_
  have hrangeG : range (G t ∘ ψ t) = range (G t) := by
    rw [range_comp, (hψ t ht).range_eq, image_univ]
  have hGψ_ba : BddAbove (range (G t ∘ ψ t)) := hrangeG.symm ▸ hG_ba t ht
  have hle : sSup (range (composeHamiltonian ψ H G t)) ≤
      sSup (range (H t)) + sSup (range (G t ∘ ψ t)) :=
    ciSup_add_le_ciSup_add_ciSup (hH_ba t ht) hGψ_ba
  rwa [hrangeG] at hle

/-- Triangle inequality for the negative Hofer variation along `composeHamiltonian`:
$\mathcal{E}^-(H \#_{\psi} G) \le \mathcal{E}^-(H) + \mathcal{E}^-(G)$. -/
theorem negHoferVar_composeHamiltonian_le [Nonempty X] {ψ : ℝ → X → X} {H G : ℝ → X → ℝ}
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (ψ t))
    (hH_bb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (H t)))
    (hG_bb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (G t)))
    (hHG_int : IntervalIntegrable (fun t ↦ sInf (range (composeHamiltonian ψ H G t))) volume 0 1)
    (hH_int : IntervalIntegrable (fun t ↦ sInf (range (H t))) volume 0 1)
    (hG_int : IntervalIntegrable (fun t ↦ sInf (range (G t))) volume 0 1) :
    negHoferVar (composeHamiltonian ψ H G) ≤ negHoferVar H + negHoferVar G := by
  have hHGn : IntervalIntegrable (fun t ↦ -sInf (range (composeHamiltonian ψ H G t))) volume 0 1 :=
    hHG_int.neg
  have hHn : IntervalIntegrable (fun t ↦ -sInf (range (H t))) volume 0 1 := hH_int.neg
  have hGn : IntervalIntegrable (fun t ↦ -sInf (range (G t))) volume 0 1 := hG_int.neg
  rw [negHoferVar_def, negHoferVar_def, negHoferVar_def, ← intervalIntegral.integral_add hHn hGn]
  refine intervalIntegral.integral_mono_on zero_le_one hHGn (hHn.add hGn) fun t ht ↦ ?_
  have hrangeG : range (G t ∘ ψ t) = range (G t) := by
    rw [range_comp, (hψ t ht).range_eq, image_univ]
  have hGψ_bb : BddBelow (range (G t ∘ ψ t)) := hrangeG.symm ▸ hG_bb t ht
  have hle : sInf (range (H t)) + sInf (range (G t ∘ ψ t)) ≤
      sInf (range (composeHamiltonian ψ H G t)) :=
    ciInf_add_ciInf_le_ciInf_add (hH_bb t ht) hGψ_bb
  rw [hrangeG] at hle
  linarith

/-- Triangle inequality for the Hofer oscillation pseudonorm along `composeHamiltonian`:
$\lVert H \#_{\psi} G \rVert_{\mathrm{H}} \le \lVert H \rVert_{\mathrm{H}} +
\lVert G \rVert_{\mathrm{H}}$. -/
theorem hoferOscillation_composeHamiltonian_le [Nonempty X] {ψ : ℝ → X → X} {H G : ℝ → X → ℝ}
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (ψ t))
    (hH_ba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (H t)))
    (hH_bb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (H t)))
    (hG_ba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (G t)))
    (hG_bb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (G t)))
    (hHG_sup : IntervalIntegrable (fun t ↦ sSup (range (composeHamiltonian ψ H G t))) volume 0 1)
    (hHG_inf : IntervalIntegrable (fun t ↦ sInf (range (composeHamiltonian ψ H G t))) volume 0 1)
    (hH_sup : IntervalIntegrable (fun t ↦ sSup (range (H t))) volume 0 1)
    (hH_inf : IntervalIntegrable (fun t ↦ sInf (range (H t))) volume 0 1)
    (hG_sup : IntervalIntegrable (fun t ↦ sSup (range (G t))) volume 0 1)
    (hG_inf : IntervalIntegrable (fun t ↦ sInf (range (G t))) volume 0 1) :
    hoferOscillation (composeHamiltonian ψ H G) ≤
      hoferOscillation H + hoferOscillation G := by
  rw [hoferOscillation_eq_posHoferVar_add_negHoferVar hHG_sup hHG_inf,
    hoferOscillation_eq_posHoferVar_add_negHoferVar hH_sup hH_inf,
    hoferOscillation_eq_posHoferVar_add_negHoferVar hG_sup hG_inf]
  have hpos := posHoferVar_composeHamiltonian_le hψ hH_ba hG_ba hHG_sup hH_sup hG_sup
  have hneg := negHoferVar_composeHamiltonian_le hψ hH_bb hG_bb hHG_inf hH_inf hG_inf
  linarith

end HoferCalculus

/-! ### 4. Non-Vacuous Oscillation Witness on $\mathbb{R} \times \mathbb{R}$ -/

section Witnesses

private lemma bddAbove_sin_fst : BddAbove (range fun p : ℝ × ℝ ↦ Real.sin p.1) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact Real.sin_le_one p.1⟩

private lemma bddBelow_sin_fst : BddBelow (range fun p : ℝ × ℝ ↦ Real.sin p.1) :=
  ⟨-1, by rintro _ ⟨p, rfl⟩; exact Real.neg_one_le_sin p.1⟩

private lemma spatialOscillation_sin_fst :
    spatialOscillation (fun p : ℝ × ℝ ↦ Real.sin p.1) = 2 := by
  have hsup : sSup (range fun p : ℝ × ℝ ↦ Real.sin p.1) = 1 := by
    apply le_antisymm
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      exact Real.sin_le_one p.1
    · have hmem : (1 : ℝ) ∈ range (fun p : ℝ × ℝ ↦ Real.sin p.1) :=
        ⟨(Real.pi / 2, 0), Real.sin_pi_div_two⟩
      exact le_csSup bddAbove_sin_fst hmem
  have hinf : sInf (range fun p : ℝ × ℝ ↦ Real.sin p.1) = -1 := by
    apply le_antisymm
    · have hmem : (-1 : ℝ) ∈ range (fun p : ℝ × ℝ ↦ Real.sin p.1) :=
        ⟨(-(Real.pi / 2), 0), by
          change Real.sin (-(Real.pi / 2)) = -1
          rw [Real.sin_neg, Real.sin_pi_div_two]⟩
      exact csInf_le bddBelow_sin_fst hmem
    · refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      exact Real.neg_one_le_sin p.1
  rw [spatialOscillation_def, hsup, hinf]
  norm_num

/-- Non-vacuous witness on the nontrivial phase plane $\mathbb{R} \times \mathbb{R}$ exhibiting both
a bounded function with strictly positive spatial oscillation ($\mathrm{osc} = 2$) and a bounded
function with zero spatial oscillation. -/
theorem exists_spatialOscillation_pos_and_eq_zero :
    Nontrivial (ℝ × ℝ) ∧
      (∃ f : ℝ × ℝ → ℝ, BddAbove (range f) ∧ BddBelow (range f) ∧ 0 < spatialOscillation f) ∧
      ∃ g : ℝ × ℝ → ℝ, BddAbove (range g) ∧ BddBelow (range g) ∧ spatialOscillation g = 0 := by
  refine ⟨inferInstance, ⟨fun p ↦ Real.sin p.1, bddAbove_sin_fst, bddBelow_sin_fst, ?_⟩,
    ⟨fun _ ↦ 3, ⟨3, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
      ⟨3, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, spatialOscillation_const 3⟩⟩
  rw [spatialOscillation_sin_fst]
  norm_num

end Witnesses

end TauCeti.Floer

end
