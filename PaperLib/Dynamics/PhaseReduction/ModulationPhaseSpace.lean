module

public import PaperLib.Dynamics.Flow.SubmanifoldChart
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Input-Output Modulations, Instantaneous Gain, and Modulation Phase Space

This module formalizes bivariate modulation operators $f \colon \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$, their instantaneous gain $G(x, z) = \partial_z f(x, z)$, the three-dimensional
modulation phase space $((z, f(x, z)), G(x, z))$ over `(ℝ × ℝ) × ℝ` (together with its
canonical continuous linear equivalence to `EuclideanSpace ℝ (Fin 3)`), chain-rule and
dimension-collapse theorems for linear modulations, symmetry reflections, and the dichotomy
between linearly modulated and gain-modulated couplings.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `Dynamics.inputLinearMod`, `Dynamics.outputLinearMod`, `Dynamics.gainMod`: input-linear
  $g(z + h(x))$, output-linear $g(z) + h(x)$, and multiplicative-gain $g(z \cdot h(x))$
  modulations of a scalar nonlinearity $g$ by a modulating profile $h$.
* `Dynamics.instGain`: instantaneous gain $G(x, z) = \partial_z f(x, z)$.
* `Dynamics.modPhaseMap`, `Dynamics.modPhaseSpaceEquiv`, `Dynamics.modPhaseVec`,
  `Dynamics.modPhaseImage`, `Dynamics.trajModPhase`: modulation phase map
  $(x, z) \mapsto ((z, f(x, z)), \partial_z f(x, z))$, equivalence with $\mathbb{R}^3$,
  phase image, and trajectory lifting $\gamma \mapsto ((z(t), f(x(t), z(t))), G(x(t), z(t)))$.
* `Dynamics.instGain_inputLinearMod`, `Dynamics.instGain_outputLinearMod`,
  `Dynamics.instGain_gainMod`: exact instantaneous-gain identities without extraneous
  differentiability hypotheses.
* `Dynamics.inputLinearMod_gain_eq_of_output_eq`, `Dynamics.exists_map_inputLinearMod_gain`,
  `Dynamics.exists_graph_IO_inputLinearMod`, `Dynamics.inputLinearMod_output_eq_of_gain_eq`,
  `Dynamics.inputLinearMod_output_iff_gain_of_injective`, `Dynamics.inputLinearMod_even_symmetry`:
  gain-output functional collapse, bijective output-gain correspondence for monotone/injective
  activations, and vertical reflection symmetry for even activations.
* `Dynamics.outputLinearMod_gain_eq_of_input_eq`, `Dynamics.exists_map_outputLinearMod_gain`,
  `Dynamics.modPhaseImage_outputLinearMod_eq_graph`,
  `Dynamics.isCkSubmanifold_modPhaseImage_outputLinearMod`,
  `Dynamics.exists_graph_IO_outputLinearMod`,
  `Dynamics.outputLinearMod_harmonic_polar_symmetry`: input-determined gain collapse, $C^k$
  two-dimensional graph submanifold structure of the modulation phase image, and half-period
  antipodal polarity symmetry.
* `Dynamics.IsLinearModulatedCoupling`, `Dynamics.IsGainModulatedCoupling`,
  `Dynamics.isGainModulatedCoupling_iff_not_isLinearModulatedCoupling`,
  `Dynamics.isGainModulatedCoupling_of_vanishing_axes`,
  `Dynamics.not_exists_inputLinearMod_swapped_of_vanishing_axes`,
  `Dynamics.exists_collapse_of_regular_linearMod`,
  `Dynamics.exists_collapse_of_isLinearModulatedCoupling`,
  `Dynamics.isLinearModulatedCoupling_outputLinearMod`: two-class coupling partition, vanishing-axes
  obstruction to linear modulation, graph/curve collapse theorems, and explicit separation
  witnesses.
-/

public section

namespace Dynamics

open Set

/-! ### Modulation operators, instantaneous gain, and modulation phase space -/

section BasicDefs

/-- Input-linear modulation $f(x, z) = g(z + h(x))$ shifting the input to $g$ by $h(x)$. -/
def inputLinearMod (g h : ℝ → ℝ) (x z : ℝ) : ℝ :=
  g (z + h x)

/-- Definitional equality for `Dynamics.inputLinearMod`. -/
theorem inputLinearMod_def (g h : ℝ → ℝ) :
    inputLinearMod g h = fun x z ↦ g (z + h x) := by
  rfl

/-- Evaluation rule for `Dynamics.inputLinearMod`. -/
@[simp, grind =]
theorem inputLinearMod_apply (g h : ℝ → ℝ) (x z : ℝ) :
    inputLinearMod g h x z = g (z + h x) := by
  rfl

/-- Output-linear modulation $f(x, z) = g(z) + h(x)$ adding $h(x)$ to the output of $g$. -/
def outputLinearMod (g h : ℝ → ℝ) (x z : ℝ) : ℝ :=
  g z + h x

/-- Definitional equality for `Dynamics.outputLinearMod`. -/
theorem outputLinearMod_def (g h : ℝ → ℝ) :
    outputLinearMod g h = fun x z ↦ g z + h x := by
  rfl

/-- Evaluation rule for `Dynamics.outputLinearMod`. -/
@[simp, grind =]
theorem outputLinearMod_apply (g h : ℝ → ℝ) (x z : ℝ) :
    outputLinearMod g h x z = g z + h x := by
  rfl

/-- Multiplicative-gain modulation $f(x, z) = g(z \cdot h(x))$ scaling the input to $g$ by
$h(x)$. -/
def gainMod (g h : ℝ → ℝ) (x z : ℝ) : ℝ :=
  g (z * h x)

/-- Definitional equality for `Dynamics.gainMod`. -/
theorem gainMod_def (g h : ℝ → ℝ) :
    gainMod g h = fun x z ↦ g (z * h x) := by
  rfl

/-- Evaluation rule for `Dynamics.gainMod`. -/
@[simp, grind =]
theorem gainMod_apply (g h : ℝ → ℝ) (x z : ℝ) :
    gainMod g h x z = g (z * h x) := by
  rfl

/-- Instantaneous gain $G(x, z) = \partial_z f(x, z)$ of a bivariate coupling $f$. -/
noncomputable def instGain (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv (f x) z

/-- Definitional equality for `Dynamics.instGain`. -/
theorem instGain_def (f : ℝ → ℝ → ℝ) :
    instGain f = fun x z ↦ deriv (f x) z := by
  rfl

/-- Evaluation rule for `Dynamics.instGain`. -/
theorem instGain_apply (f : ℝ → ℝ → ℝ) (x z : ℝ) :
    instGain f x z = deriv (f x) z := by
  rfl

/-- The three-dimensional modulation phase space map
$(x, z) \mapsto ((z, f(x, z)), \partial_z f(x, z))$ into `(ℝ × ℝ) × ℝ`. -/
noncomputable def modPhaseMap (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.2, f p.1 p.2), instGain f p.1 p.2)

/-- Definitional equality for `Dynamics.modPhaseMap`. -/
theorem modPhaseMap_def (f : ℝ → ℝ → ℝ) :
    modPhaseMap f = fun p ↦ ((p.2, f p.1 p.2), instGain f p.1 p.2) := by
  rfl

/-- Evaluation rule for `Dynamics.modPhaseMap`. -/
@[simp, grind =]
theorem modPhaseMap_apply (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    modPhaseMap f p = ((p.2, f p.1 p.2), instGain f p.1 p.2) := by
  rfl

private def modPhaseLinearEquiv : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q.1.1, q.1.2, q.2]
  invFun v := ((v 0, v 1), v 2)
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' q₁ q₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' c q := by
    ext i
    fin_cases i <;> simp

/-- Canonical continuous linear equivalence between `(ℝ × ℝ) × ℝ` and
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modPhaseSpaceEquiv : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modPhaseLinearEquiv.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- Definitional evaluation of `Dynamics.modPhaseSpaceEquiv` on coordinates. -/
theorem modPhaseSpaceEquiv_apply (q : (ℝ × ℝ) × ℝ) :
    modPhaseSpaceEquiv q =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q.1.1, q.1.2, q.2] := by
  rfl

/-- Inverse coordinate evaluation of `Dynamics.modPhaseSpaceEquiv`. -/
theorem modPhaseSpaceEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    modPhaseSpaceEquiv.symm v = ((v 0, v 1), v 2) := by
  rfl

/-- The modulation phase space map valued in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modPhaseVec (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  modPhaseSpaceEquiv (modPhaseMap f p)

/-- Definitional equality for `Dynamics.modPhaseVec`. -/
theorem modPhaseVec_def (f : ℝ → ℝ → ℝ) :
    modPhaseVec f = fun p ↦ modPhaseSpaceEquiv (modPhaseMap f p) := by
  rfl

/-- Evaluation rule for `Dynamics.modPhaseVec`. -/
theorem modPhaseVec_apply (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    modPhaseVec f p =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.2, f p.1 p.2, instGain f p.1 p.2] := by
  rfl

/-- The modulation phase image of $f$, consisting of all points
$((z, f(x, z)), \partial_z f(x, z)) \in (\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$. -/
noncomputable def modPhaseImage (f : ℝ → ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  Set.range (modPhaseMap f)

/-- Definitional equality for `Dynamics.modPhaseImage`. -/
theorem modPhaseImage_def (f : ℝ → ℝ → ℝ) :
    modPhaseImage f = Set.range (modPhaseMap f) := by
  rfl

/-- Membership characterization for `Dynamics.modPhaseImage`. -/
theorem mem_modPhaseImage_iff {f : ℝ → ℝ → ℝ} {q : (ℝ × ℝ) × ℝ} :
    q ∈ modPhaseImage f ↔ ∃ x z : ℝ, ((z, f x z), instGain f x z) = q :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨x, z, h⟩ ↦ ⟨(x, z), h⟩⟩

/-- Lift of a three-dimensional trajectory $\gamma \colon \mathbb{R} \to (\mathrm{Fin}\,3 \to
\mathbb{R})$ to modulation phase space via $(x(t), z(t)) = (\gamma(t)_0, \gamma(t)_2)$. -/
noncomputable def trajModPhase (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  modPhaseMap f (γ t 0, γ t 2)

/-- Definitional equality for `Dynamics.trajModPhase`. -/
theorem trajModPhase_def (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) :
    trajModPhase f γ = fun t ↦ modPhaseMap f (γ t 0, γ t 2) := by
  rfl

/-- Evaluation rule for `Dynamics.trajModPhase`. -/
@[simp, grind =]
theorem trajModPhase_apply (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    trajModPhase f γ t = ((γ t 2, f (γ t 0) (γ t 2)), instGain f (γ t 0) (γ t 2)) := by
  rfl

/-- Every point on a lifted trajectory lies in `Dynamics.modPhaseImage`. -/
theorem trajModPhase_mem_modPhaseImage (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    trajModPhase f γ t ∈ modPhaseImage f :=
  ⟨(γ t 0, γ t 2), rfl⟩

/-- The full range of any lifted trajectory is contained in `Dynamics.modPhaseImage`. -/
theorem range_trajModPhase_subset_modPhaseImage (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) :
    Set.range (trajModPhase f γ) ⊆ modPhaseImage f := by
  rintro _ ⟨t, rfl⟩
  exact trajModPhase_mem_modPhaseImage f γ t

end BasicDefs

/-! ### Instantaneous gain formulas and modulation collapse theorems -/

section ChainRulesAndCollapse

/-- Instantaneous gain of an input-linear modulation:
$\partial_z (g(z + h(x))) = g'(z + h(x))$. -/
@[simp, grind =]
theorem instGain_inputLinearMod (g h : ℝ → ℝ) (x z : ℝ) :
    instGain (inputLinearMod g h) x z = deriv g (z + h x) := by
  rw [instGain_apply, inputLinearMod_def]
  exact deriv_comp_add_const g (h x) z

/-- Instantaneous gain of an output-linear modulation:
$\partial_z (g(z) + h(x)) = g'(z)$. -/
@[simp, grind =]
theorem instGain_outputLinearMod (g h : ℝ → ℝ) (x z : ℝ) :
    instGain (outputLinearMod g h) x z = deriv g z := by
  rw [instGain_apply, outputLinearMod_def]
  exact deriv_add_const (h x)

/-- Instantaneous gain of a multiplicative-gain modulation:
$\partial_z (g(z \cdot h(x))) = h(x) \cdot g'(z \cdot h(x))$. -/
@[simp, grind =]
theorem instGain_gainMod (g h : ℝ → ℝ) (x z : ℝ) :
    instGain (gainMod g h) x z = h x * deriv g (z * h x) := by
  rw [instGain_apply, gainMod_def]
  dsimp only
  have hfun : (fun z' : ℝ ↦ g (z' * h x)) = fun z' : ℝ ↦ g (h x * z') := by
    funext z'
    rw [mul_comm]
  rw [hfun, deriv_comp_mul_left, smul_eq_mul, mul_comm (h x) z]

/-- Under input-linear modulation with an injective activation $g$, equal outputs force equal
instantaneous gains. -/
theorem inputLinearMod_gain_eq_of_output_eq {g h : ℝ → ℝ} (hg : Function.Injective g)
    {x₁ z₁ x₂ z₂ : ℝ} (heq : inputLinearMod g h x₁ z₁ = inputLinearMod g h x₂ z₂) :
    instGain (inputLinearMod g h) x₁ z₁ = instGain (inputLinearMod g h) x₂ z₂ := by
  rw [instGain_inputLinearMod, instGain_inputLinearMod]
  exact congrArg (deriv g) (hg heq)

/-- Under input-linear modulation with an injective activation $g$, the instantaneous gain factors
through a single scalar function of the output. -/
theorem exists_map_inputLinearMod_gain {g : ℝ → ℝ} (hg : Function.Injective g) (h : ℝ → ℝ) :
    ∃ ϕ : ℝ → ℝ, ∀ x z : ℝ, instGain (inputLinearMod g h) x z = ϕ (inputLinearMod g h x z) := by
  refine ⟨fun y ↦ deriv g (Function.invFun g y), fun x z ↦ ?_⟩
  dsimp only
  rw [instGain_inputLinearMod, inputLinearMod_apply, Function.leftInverse_invFun hg]

/-- Under input-linear modulation with an injective activation $g$, the modulation phase image
is contained in a graph over the $(I, O)$ plane depending only on the output coordinate. -/
theorem exists_graph_IO_inputLinearMod {g : ℝ → ℝ} (hg : Function.Injective g) (h : ℝ → ℝ) :
    ∃ ϕ : ℝ → ℝ, modPhaseImage (inputLinearMod g h) ⊆ graphSet (fun p : ℝ × ℝ ↦ ϕ p.2) := by
  obtain ⟨ϕ, hϕ⟩ := exists_map_inputLinearMod_gain hg h
  refine ⟨ϕ, ?_⟩
  rintro q ⟨⟨x, z⟩, rfl⟩
  rw [mem_graphSet_iff]
  exact hϕ x z

/-- Under input-linear modulation with an injective derivative $g'$, equal instantaneous gains
force equal outputs. -/
theorem inputLinearMod_output_eq_of_gain_eq {g h : ℝ → ℝ} (hg' : Function.Injective (deriv g))
    {x₁ z₁ x₂ z₂ : ℝ}
    (heq : instGain (inputLinearMod g h) x₁ z₁ = instGain (inputLinearMod g h) x₂ z₂) :
    inputLinearMod g h x₁ z₁ = inputLinearMod g h x₂ z₂ := by
  rw [instGain_inputLinearMod, instGain_inputLinearMod] at heq
  exact congrArg g (hg' heq)

/-- Under input-linear modulation where both $g$ and $g'$ are injective, outputs coincide if and
only if instantaneous gains coincide. -/
theorem inputLinearMod_output_iff_gain_of_injective {g h : ℝ → ℝ} (hg : Function.Injective g)
    (hg' : Function.Injective (deriv g)) (x₁ z₁ x₂ z₂ : ℝ) :
    inputLinearMod g h x₁ z₁ = inputLinearMod g h x₂ z₂ ↔
      instGain (inputLinearMod g h) x₁ z₁ = instGain (inputLinearMod g h) x₂ z₂ :=
  ⟨inputLinearMod_gain_eq_of_output_eq hg, inputLinearMod_output_eq_of_gain_eq hg'⟩

private lemma deriv_neg_of_even {g : ℝ → ℝ} (hg : ∀ u : ℝ, g (-u) = g u) (u : ℝ) :
    deriv g (-u) = -deriv g u := by
  have hcomp : deriv (fun v : ℝ ↦ g (-v)) u = -deriv g (-u) := deriv_comp_neg g u
  have hfun : (fun v : ℝ ↦ g (-v)) = g := funext hg
  rw [hfun] at hcomp
  linarith

/-- Pointwise even-activation symmetry of input-linear modulation: whenever $g$ is even and
$z_2 + h(x_2) = -(z_1 + h(x_1))$, the outputs coincide and the instantaneous gains negate. -/
theorem inputLinearMod_even_pointwise {g h : ℝ → ℝ} (hg : ∀ u : ℝ, g (-u) = g u)
    {x₁ z₁ x₂ z₂ : ℝ} (hsum : z₂ + h x₂ = -(z₁ + h x₁)) :
    inputLinearMod g h x₂ z₂ = inputLinearMod g h x₁ z₁ ∧
      instGain (inputLinearMod g h) x₂ z₂ = -instGain (inputLinearMod g h) x₁ z₁ := by
  rw [inputLinearMod_apply, inputLinearMod_apply, instGain_inputLinearMod,
    instGain_inputLinearMod, hsum]
  exact ⟨hg _, deriv_neg_of_even hg _⟩

/-- Vertical gain-reflection symmetry in modulation phase space for input-linear modulation with
an even activation $g$ and surjective bias $h$: $(z, y, G) \in \mathrm{im}(\Phi_f)$ implies
$(z, y, -G) \in \mathrm{im}(\Phi_f)$. -/
theorem inputLinearMod_even_symmetry {g h : ℝ → ℝ} (hg : ∀ u : ℝ, g (-u) = g u)
    (hh : Function.Surjective h) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ modPhaseImage (inputLinearMod g h)) :
    (q.1, -q.2) ∈ modPhaseImage (inputLinearMod g h) := by
  rcases hq with ⟨⟨x, z⟩, rfl⟩
  obtain ⟨x', hx'⟩ := hh (-(2 * z + h x))
  have hsum : z + h x' = -(z + h x) := by linarith
  obtain ⟨hO, hG⟩ := inputLinearMod_even_pointwise hg hsum
  refine ⟨(x', z), ?_⟩
  rw [modPhaseMap_apply, hO, hG]
  rfl

/-- Under output-linear modulation, equal inputs $z_1 = z_2$ force equal instantaneous gains
regardless of the modulating profile $h$. -/
theorem outputLinearMod_gain_eq_of_input_eq (g h : ℝ → ℝ) {x₁ z₁ x₂ z₂ : ℝ} (hz : z₁ = z₂) :
    instGain (outputLinearMod g h) x₁ z₁ = instGain (outputLinearMod g h) x₂ z₂ := by
  rw [instGain_outputLinearMod, instGain_outputLinearMod, hz]

/-- Under output-linear modulation, the instantaneous gain depends only on the input $z$. -/
theorem exists_map_outputLinearMod_gain (g h : ℝ → ℝ) :
    ∃ ϕ : ℝ → ℝ, ∀ x z : ℝ, instGain (outputLinearMod g h) x z = ϕ z :=
  ⟨deriv g, fun _ _ ↦ instGain_outputLinearMod g h _ _⟩

/-- When the modulating bias $h$ is surjective, the modulation phase image of an output-linear
modulation coincides with the full graph of $(z, y) \mapsto g'(z)$ over $\mathbb{R}^2$. -/
theorem modPhaseImage_outputLinearMod_eq_graph {g h : ℝ → ℝ} (hh : Function.Surjective h) :
    modPhaseImage (outputLinearMod g h) = graphSet (fun p : ℝ × ℝ ↦ deriv g p.1) := by
  ext ⟨⟨z, y⟩, G⟩
  simp only [mem_modPhaseImage_iff, mem_graphSet_iff, outputLinearMod_apply,
    instGain_outputLinearMod]
  constructor
  · rintro ⟨x, z', hEq⟩
    have hz : z' = z := congrArg (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) hEq
    have hG : deriv g z' = G := congrArg Prod.snd hEq
    rw [← hG, hz]
  · intro hG
    obtain ⟨x, hx⟩ := hh (y - g z)
    refine ⟨x, z, ?_⟩
    ext <;> simp [hx, hG]

/-- For $1 \le k$, a $C^{k+1}$ activation $g$, and a surjective bias $h$, the modulation phase image
of `Dynamics.outputLinearMod g h` is a two-dimensional $C^k$ submanifold of `(ℝ × ℝ) × ℝ`. -/
theorem isCkSubmanifold_modPhaseImage_outputLinearMod {k : ℕ∞} (hk : 1 ≤ k)
    {g h : ℝ → ℝ} (hg : ContDiff ℝ ((k : WithTop ℕ∞) + 1) g)
    (hh : Function.Surjective h) :
    IsCkSubmanifold k Set.univ (modPhaseImage (outputLinearMod g h)) 2 := by
  rw [modPhaseImage_outputLinearMod_eq_graph hh]
  have hg' : ContDiff ℝ (k : WithTop ℕ∞) (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hgraph : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv g p.1) :=
    hg'.comp contDiff_fst
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [← hfin]
  exact isCkSubmanifold_graphSet hk hgraph

/-- For any output-linear modulation, the modulation phase image is contained in a graph over the
$(I, O)$ plane depending only on the input coordinate. -/
theorem exists_graph_IO_outputLinearMod (g h : ℝ → ℝ) :
    ∃ ϕ : ℝ → ℝ, modPhaseImage (outputLinearMod g h) ⊆ graphSet (fun p : ℝ × ℝ ↦ ϕ p.1) := by
  refine ⟨deriv g, ?_⟩
  rintro q ⟨⟨x, z⟩, rfl⟩
  simp

private lemma deriv_add_of_antiperiodic {g : ℝ → ℝ} {L : ℝ}
    (hg : ∀ z : ℝ, g (z + L) = -g z) (z : ℝ) :
    deriv g (z + L) = -deriv g z := by
  have hfun : (fun t : ℝ ↦ g (t + L)) = -g := funext hg
  have hcomp : deriv (fun t : ℝ ↦ g (t + L)) z = deriv g (z + L) := deriv_comp_add_const g L z
  rw [← hcomp, hfun, deriv.neg]

/-- Harmonic polar (antipodal) symmetry in modulation phase space for output-linear modulation:
if $g(z + L) = -g(z)$ for all $z$ and $h$ is sign-symmetric ($\forall x,\, \exists x',\,
h(x') = -h(x)$), then $(z, y, G) \in \mathrm{im}(\Phi_f)$ implies
$(z + L, -y, -G) \in \mathrm{im}(\Phi_f)$. -/
theorem outputLinearMod_harmonic_polar_symmetry {g h : ℝ → ℝ} {L : ℝ}
    (hg : ∀ z : ℝ, g (z + L) = -g z) (hh : ∀ x : ℝ, ∃ x' : ℝ, h x' = -h x)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ modPhaseImage (outputLinearMod g h)) :
    ((q.1.1 + L, -q.1.2), -q.2) ∈ modPhaseImage (outputLinearMod g h) := by
  rcases hq with ⟨⟨x, z⟩, rfl⟩
  obtain ⟨x', hx'⟩ := hh x
  refine ⟨(x', z + L), ?_⟩
  simp only [modPhaseMap_apply, outputLinearMod_apply, instGain_outputLinearMod]
  rw [hg z, hx', deriv_add_of_antiperiodic hg z]
  ext <;> simp [add_comm]

end ChainRulesAndCollapse

/-! ### Two-class coupling partition and non-collapse separation witnesses -/

section CouplingPartition

/-- A bivariate coupling $f(x, z)$ is linearly modulated if it is either input-linear
$g(z + h(x))$ or output-linear $g(z) + h(x)$ for some $g, h \colon \mathbb{R} \to \mathbb{R}$. -/
def IsLinearModulatedCoupling (f : ℝ → ℝ → ℝ) : Prop :=
  (∃ g h : ℝ → ℝ, f = inputLinearMod g h) ∨ (∃ g h : ℝ → ℝ, f = outputLinearMod g h)

/-- Definitional equality for `Dynamics.IsLinearModulatedCoupling`. -/
theorem isLinearModulatedCoupling_def (f : ℝ → ℝ → ℝ) :
    IsLinearModulatedCoupling f =
      ((∃ g h : ℝ → ℝ, f = inputLinearMod g h) ∨ (∃ g h : ℝ → ℝ, f = outputLinearMod g h)) := by
  rfl

/-- Characterization of `Dynamics.IsLinearModulatedCoupling`. -/
theorem isLinearModulatedCoupling_iff {f : ℝ → ℝ → ℝ} :
    IsLinearModulatedCoupling f ↔
      (∃ g h : ℝ → ℝ, f = inputLinearMod g h) ∨ (∃ g h : ℝ → ℝ, f = outputLinearMod g h) :=
  Iff.rfl

/-- A bivariate coupling $f(x, z)$ is nonlinearly modulated (referred to as gain-modulated in the
linear/non-linear modulation dichotomy) if it cannot be represented as an input-linear or
output-linear modulation. Note that this is defined as `¬IsLinearModulatedCoupling f`, which
strictly includes non-degenerate multiplicative `gainMod` couplings. -/
def IsGainModulatedCoupling (f : ℝ → ℝ → ℝ) : Prop :=
  ¬IsLinearModulatedCoupling f

/-- Definitional equality for `Dynamics.IsGainModulatedCoupling`. -/
theorem isGainModulatedCoupling_def (f : ℝ → ℝ → ℝ) :
    IsGainModulatedCoupling f = ¬IsLinearModulatedCoupling f := by
  rfl

/-- Characterization of `Dynamics.IsGainModulatedCoupling`. -/
@[grind =]
theorem isGainModulatedCoupling_iff {f : ℝ → ℝ → ℝ} :
    IsGainModulatedCoupling f ↔ ¬IsLinearModulatedCoupling f :=
  Iff.rfl

/-- Every coupling is gain-modulated if and only if it is not linearly modulated. -/
theorem isGainModulatedCoupling_iff_not_isLinearModulatedCoupling (f : ℝ → ℝ → ℝ) :
    IsGainModulatedCoupling f ↔ ¬IsLinearModulatedCoupling f :=
  isGainModulatedCoupling_iff

/-- Every input-linear modulation is linearly modulated. -/
theorem isLinearModulatedCoupling_inputLinearMod (g h : ℝ → ℝ) :
    IsLinearModulatedCoupling (inputLinearMod g h) :=
  Or.inl ⟨g, h, rfl⟩

/-- Every output-linear modulation is linearly modulated. -/
theorem isLinearModulatedCoupling_outputLinearMod (g h : ℝ → ℝ) :
    IsLinearModulatedCoupling (outputLinearMod g h) :=
  Or.inr ⟨g, h, rfl⟩

/-- Any non-identically-zero coupling vanishing along both coordinate axes $x = 0$ and $z = 0$
is gain-modulated (cannot be written in either input-linear or output-linear form). -/
theorem isGainModulatedCoupling_of_vanishing_axes {f : ℝ → ℝ → ℝ}
    (hx : ∀ z : ℝ, f 0 z = 0) (hz : ∀ x : ℝ, f x 0 = 0)
    (hne : ∃ x₀ z₀ : ℝ, f x₀ z₀ ≠ 0) :
    IsGainModulatedCoupling f := by
  rw [isGainModulatedCoupling_iff, isLinearModulatedCoupling_iff]
  rintro (⟨g, h, rfl⟩ | ⟨g, h, rfl⟩)
  · obtain ⟨x₀, z₀, hne₀⟩ := hne
    have hzero : ∀ u : ℝ, g u = 0 := by
      intro u
      have hu := hx (u - h 0)
      simpa [inputLinearMod_apply] using hu
    exact hne₀ (by simp [hzero])
  · obtain ⟨x₀, z₀, hne₀⟩ := hne
    have h1 : g z₀ + h 0 = 0 := hx z₀
    have h2 : g 0 + h x₀ = 0 := hz x₀
    have h3 : g 0 + h 0 = 0 := hx 0
    have hval : outputLinearMod g h x₀ z₀ = 0 := by
      rw [outputLinearMod_apply]
      linarith
    exact hne₀ hval

/-- Any non-identically-zero coupling vanishing along $z = 0$ cannot be written in the swapped
input-linear form $g(x + h(z))$ either. -/
theorem not_exists_inputLinearMod_swapped_of_vanishing_axes {f : ℝ → ℝ → ℝ}
    (hz : ∀ x : ℝ, f x 0 = 0) (hne : ∃ x₀ z₀ : ℝ, f x₀ z₀ ≠ 0) :
    ¬∃ g h : ℝ → ℝ, ∀ x z : ℝ, f x z = inputLinearMod g h z x := by
  rintro ⟨g, h, hEq⟩
  obtain ⟨x₀, z₀, hne₀⟩ := hne
  have hzero : ∀ u : ℝ, g u = 0 := by
    intro u
    have hu := hz (u - h 0)
    rw [hEq (u - h 0) 0, inputLinearMod_apply, sub_add_cancel] at hu
    exact hu
  apply hne₀
  rw [hEq x₀ z₀, inputLinearMod_apply, hzero]

/-- Any regular linearly modulated coupling (either input-linear with injective $g$, or
output-linear) collapses into the graph of a single map $\Phi \colon \mathbb{R}^2 \to \mathbb{R}$
over the $(I, O)$ plane. -/
theorem exists_collapse_of_regular_linearMod {f : ℝ → ℝ → ℝ}
    (hf : (∃ g h : ℝ → ℝ, Function.Injective g ∧ f = inputLinearMod g h) ∨
      (∃ g h : ℝ → ℝ, f = outputLinearMod g h)) :
    ∃ Φ : ℝ × ℝ → ℝ, modPhaseImage f ⊆ graphSet Φ := by
  rcases hf with ⟨g, h, hg, rfl⟩ | ⟨g, h, rfl⟩
  · obtain ⟨ϕ, hϕ⟩ := exists_graph_IO_inputLinearMod hg h
    exact ⟨fun p : ℝ × ℝ ↦ ϕ p.2, hϕ⟩
  · obtain ⟨ϕ, hϕ⟩ := exists_graph_IO_outputLinearMod g h
    exact ⟨fun p : ℝ × ℝ ↦ ϕ p.1, hϕ⟩

/-- Every $C^2$ linearly modulated coupling collapses in modulation phase space: either its
$(O, G)$ projection lies on a $C^1$ one-dimensional curve $\gamma \colon \mathbb{R} \to
\mathbb{R}^2$ (input-linear case), or its full modulation phase image lies on the graph of a
$C^1$ function of the input $I$ alone (output-linear case). -/
theorem exists_collapse_of_isLinearModulatedCoupling {f : ℝ → ℝ → ℝ}
    (hf : IsLinearModulatedCoupling f) (hc : ∀ x : ℝ, ContDiff ℝ 2 (f x)) :
    (∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ 1 γ ∧ ∀ q ∈ modPhaseImage f, (q.1.2, q.2) ∈ Set.range γ) ∨
      (∃ ϕ : ℝ → ℝ, ContDiff ℝ 1 ϕ ∧ modPhaseImage f ⊆ graphSet (fun p : ℝ × ℝ ↦ ϕ p.1)) := by
  rcases hf with ⟨g, h, rfl⟩ | ⟨g, h, rfl⟩
  · have hg_eq : g = fun u : ℝ ↦ inputLinearMod g h 0 (u - h 0) := by
      funext u
      simp
    have hg_cd2 : ContDiff ℝ 2 g := by
      rw [hg_eq]
      exact (hc 0).comp (contDiff_id.sub contDiff_const)
    have hg_cd1 : ContDiff ℝ 1 (deriv g) :=
      (contDiff_succ_iff_deriv.mp (hg_cd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g)).2.2
    refine Or.inl ⟨fun u ↦ (g u, deriv g u), (hg_cd2.of_le (by decide)).prodMk hg_cd1, ?_⟩
    rintro q ⟨⟨x, z⟩, rfl⟩
    exact ⟨z + h x, by simp⟩
  · have hg_eq : g = fun z : ℝ ↦ outputLinearMod g h 0 z - h 0 := by
      funext z
      simp
    have hg_cd2 : ContDiff ℝ 2 g := by
      rw [hg_eq]
      exact (hc 0).sub contDiff_const
    have hg_cd1 : ContDiff ℝ 1 (deriv g) :=
      (contDiff_succ_iff_deriv.mp (hg_cd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g)).2.2
    refine Or.inr ⟨deriv g, hg_cd1, ?_⟩
    rintro q ⟨⟨x, z⟩, rfl⟩
    simp

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity witness for `Dynamics.IsGainModulatedCoupling`: bilinear multiplicative coupling
$f(x, z) = z \cdot x$ is gain-modulated. -/
theorem isGainModulatedCoupling_gainMod_mul :
    IsGainModulatedCoupling (gainMod id id) := by
  refine isGainModulatedCoupling_of_vanishing_axes ?_ ?_ ⟨1, 1, by simp⟩
  · intro z
    simp
  · intro x
    simp

/-- Non-collapse witness for `Dynamics.gainMod`: the modulation phase image of
$f(x, z) = z \cdot x$ is not contained in the graph of any function over the $(I, O)$ plane,
because the vertical fiber over $(0, 0)$ contains both $0$ and $1$. -/
theorem not_exists_graph_IO_gainMod_mul :
    ¬∃ Φ : ℝ × ℝ → ℝ, modPhaseImage (gainMod id id) ⊆ graphSet Φ := by
  rintro ⟨Φ, hΦ⟩
  have hmem0 : (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ modPhaseImage (gainMod id id) := by
    refine ⟨(0, 0), ?_⟩
    simp [modPhaseMap_apply, instGain_gainMod]
  have hmem1 : (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) ∈ modPhaseImage (gainMod id id) := by
    refine ⟨(1, 0), ?_⟩
    simp [modPhaseMap_apply, instGain_gainMod]
  have heq0 : (0 : ℝ) = Φ (0, 0) := hΦ hmem0
  have heq1 : (1 : ℝ) = Φ (0, 0) := hΦ hmem1
  linarith

/-- Sharpness witness for injectivity in `Dynamics.exists_collapse_of_regular_linearMod`:
with the even activation $g(u) = u^2$ and $h = \mathrm{id}$, `Dynamics.inputLinearMod g h` does
not collapse onto any graph over the $(I, O)$ plane. -/
theorem not_exists_graph_IO_sq_inputLinearMod :
    ¬∃ Φ : ℝ × ℝ → ℝ, modPhaseImage (inputLinearMod (fun u : ℝ ↦ u ^ 2) id) ⊆ graphSet Φ := by
  rintro ⟨Φ, hΦ⟩
  have hmemPos : (((0 : ℝ), (1 : ℝ)), (2 : ℝ)) ∈
      modPhaseImage (inputLinearMod (fun u : ℝ ↦ u ^ 2) id) := by
    refine ⟨(1, 0), ?_⟩
    simp [modPhaseMap_apply, instGain_inputLinearMod]
  have hmemNeg : (((0 : ℝ), (1 : ℝ)), (-2 : ℝ)) ∈
      modPhaseImage (inputLinearMod (fun u : ℝ ↦ u ^ 2) id) := by
    refine ⟨(-1, 0), ?_⟩
    simp [modPhaseMap_apply, instGain_inputLinearMod]
  have h1 : (2 : ℝ) = Φ (0, 1) := hΦ hmemPos
  have h2 : (-2 : ℝ) = Φ (0, 1) := hΦ hmemNeg
  linarith

/-- Smooth submanifold witness: the modulation phase image of
`Dynamics.outputLinearMod Real.sin id` is a two-dimensional $C^\infty$ submanifold of
`(ℝ × ℝ) × ℝ`. -/
theorem isCkSubmanifold_modPhaseImage_outputLinearMod_sin :
    IsCkSubmanifold ⊤ Set.univ (modPhaseImage (outputLinearMod Real.sin id)) 2 :=
  isCkSubmanifold_modPhaseImage_outputLinearMod le_top Real.contDiff_sin Function.surjective_id

/-- Harmonic polar symmetry witness for `Dynamics.outputLinearMod Real.sin id` with half-period
$L = \pi$. -/
theorem outputLinearMod_harmonic_polar_symmetry_sin {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ modPhaseImage (outputLinearMod Real.sin id)) :
    ((q.1.1 + Real.pi, -q.1.2), -q.2) ∈ modPhaseImage (outputLinearMod Real.sin id) :=
  outputLinearMod_harmonic_polar_symmetry (h := id) Real.sin_add_pi (fun x ↦ ⟨-x, rfl⟩) hq

end CouplingPartition

end Dynamics
