/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.ModulatedLCA
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.TorusPeriodization
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.LocallyConvex.FinalTopology

/-!
# Exponentially Decaying Bruhat–Schwartz Spaces on Modulated LCA Groups

This module constructs the Bruhat–Schwartz spaces $\mathcal{S}_E(G)$, $\mathcal{S}_I(G)$, and
$\mathcal{S}(G)$ on an arbitrary $\mathbb{R}_{>0}$-modulated locally compact abelian group
$G \simeq_t G_1 \times \mathbb{R}$, together with their canonical locally convex topologies and
basic continuous linear operators:

1. **Circle angle lift and character-tuple pullbacks**:
   For any finite tuple of characters $\rho : \mathrm{Fin}\,d \to \widehat{G_1}$ (`CharTuple M`),
   pulling back $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d \times \mathbb{R}$ along
   `g ↦ (i ↦ circleLift (ρ i (M.projNormOne g)), M.logNorm g)` produces well-defined continuous
   functions on $G$ independent of the branch cut of `Complex.arg`.
2. **Bruhat–Schwartz spaces (`ModulatedExpSchwartz M I`, `ModulatedEntireSchwartz M`,
   `ModulatedSchwartz M`)**:
   Defined as the exact union of pullbacks from finite-dimensional smooth torus-times-line stages
   `TorusExpSchwartz d I`, endowed with the canonical locally convex inductive-limit topology
   `TauCeti.finalLocallyConvexTopology` over all character tuples. Each space is locally convex
   over $\mathbb{R}$, carries jointly continuous $\mathbb{C}$-scalar multiplication, and is
   Hausdorff (`T2Space`) whenever $I$ is nonempty.
3. **Canonical continuous linear operators**:
   - Monotonicity inclusions `inclCLM` ($\mathcal{S}_J(G) \to \mathcal{S}_I(G)$ for
     $I \subseteq J$), `ofEntireCLM` ($\mathcal{S}_E(G) \to \mathcal{S}_I(G)$), and
     `toSchwartzCLM` ($\mathcal{S}_I(G) \to \mathcal{S}(G)$ for $0 \in I$), all injective, with
     `ofEntireCLM` having dense range (`denseRange_ofEntireCLM`).
   - Group translation `translateCLM` and difference operator `diffOpCLM`
     ($(P_\gamma \phi)(g) = \phi(g) - \phi(g \cdot \gamma)$).

## Main declarations

* `circleLift`, `exists_int_circleLift_mul`, `exists_int_circleLift_zpow`
* `continuous_comp_pi_circleLift_prod_of_torusPeriodic`
* `CharTuple`, `ModulatedLCA.charCoords`, `ModulatedLCA.charTwist`
* `ModulatedExpSchwartz`, `ModulatedEntireSchwartz`, `ModulatedSchwartz`
* `ModulatedExpSchwartz.stageCLM`, `ModulatedExpSchwartz.liftCLM`, `ModulatedExpSchwartz.evalCLM`,
  `ModulatedExpSchwartz.t2Space_of_nonempty`
* `ModulatedExpSchwartz.inclCLM`, `ModulatedExpSchwartz.ofEntireCLM`,
  `ModulatedExpSchwartz.toSchwartzCLM`, `ModulatedExpSchwartz.denseRange_ofEntireCLM`
* `ModulatedExpSchwartz.translateCLM`, `ModulatedExpSchwartz.diffOpCLM`

## Source correspondence

* Section 4.5.1, Appendix D.1.7, and Corollary 4.5.3.1: Bruhat–Schwartz spaces $\mathcal{S}_E(G)$,
  $\mathcal{S}_I(G)$, $\mathcal{S}(G)$, density of $\mathcal{S}_E(G)$, and difference operators.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal Real

namespace PeriodicSchauder

open PaperLib.PeriodicSchauder

/-! ### 1. Circle angle lift and periodic continuity -/

section CircleLift

/-- Normalized real angle lift `Circle → ℝ` satisfying `Circle.exp (2 * π * circleLift z) = z`. -/
def circleLift (z : Circle) : ℝ :=
  Complex.arg (z : ℂ) / (2 * Real.pi)

/-- Definitional formula for `circleLift`. -/
theorem circleLift_def (z : Circle) :
    circleLift z = Complex.arg (z : ℂ) / (2 * Real.pi) := rfl

@[simp]
theorem circleLift_one : circleLift 1 = 0 := by
  simp [circleLift]

/-- `Circle.exp (2 * π * circleLift z) = z` for all `z : Circle`. -/
theorem circleExp_two_pi_mul_circleLift (z : Circle) :
    Circle.exp (2 * Real.pi * circleLift z) = z := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simp only [circleLift, mul_div_cancel₀ _ hpi, Circle.exp_arg]

/-- Complex exponential form of `circleExp_two_pi_mul_circleLift`. -/
theorem complexExp_two_pi_mul_circleLift (z : Circle) :
    Complex.exp ((2 * Real.pi * circleLift z : ℝ) * Complex.I) = (z : ℂ) := by
  have h := congrArg (fun w : Circle ↦ (w : ℂ)) (circleExp_two_pi_mul_circleLift z)
  simpa [Circle.coe_exp] using h

/-- Multiplicativity of `circleLift` up to an integer shift. -/
theorem exists_int_circleLift_mul (z₁ z₂ : Circle) :
    ∃ m : ℤ, circleLift (z₁ * z₂) = circleLift z₁ + circleLift z₂ + m := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Circle.exp (2 * Real.pi * circleLift (z₁ * z₂)) =
      Circle.exp (2 * Real.pi * (circleLift z₁ + circleLift z₂)) := by
    rw [circleExp_two_pi_mul_circleLift, mul_add, Circle.exp_add,
      circleExp_two_pi_mul_circleLift, circleExp_two_pi_mul_circleLift]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  refine ⟨m, ?_⟩
  have hmul : 2 * Real.pi * circleLift (z₁ * z₂) =
      2 * Real.pi * (circleLift z₁ + circleLift z₂ + m) := by
    linarith
  exact mul_left_cancel₀ hpi hmul

/-- Integer-power additivity of `circleLift` up to an integer shift. -/
theorem exists_int_circleLift_zpow (z : Circle) (k : ℤ) :
    ∃ m : ℤ, circleLift (z ^ k) = (k : ℝ) * circleLift z + m := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Circle.exp (2 * Real.pi * circleLift (z ^ k)) =
      Circle.exp (2 * Real.pi * ((k : ℝ) * circleLift z)) := by
    rw [circleExp_two_pi_mul_circleLift]
    have hpow : Circle.exp (2 * Real.pi * ((k : ℝ) * circleLift z)) =
        (Circle.exp (2 * Real.pi * circleLift z)) ^ k := by
      apply Subtype.ext
      simp only [Circle.coe_exp, Circle.coe_zpow, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [hpow, circleExp_two_pi_mul_circleLift]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  refine ⟨m, ?_⟩
  have hmul : 2 * Real.pi * circleLift (z ^ k) =
      2 * Real.pi * ((k : ℝ) * circleLift z + m) := by
    linarith
  exact mul_left_cancel₀ hpi hmul

/-- Any $\mathbb{Z}$-periodic function composed with `circleLift` is continuous on `Circle`,
because it factors through the homeomorphism `AddCircle 1 ≃ₜ Circle`. -/
theorem continuous_comp_circleLift_of_periodic {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} (hf_cont : Continuous f) (hf_per : ∀ (x : ℝ) (m : ℤ), f (x + m) = f x) :
    Continuous (fun z : Circle ↦ f (circleLift z)) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let g : AddCircle (1 : ℝ) → α := Quotient.lift f fun x y h ↦ by
    have hmem : -x + y ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.leftRel_apply (s := AddSubgroup.zmultiples (1 : ℝ))).mp h
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hxy : y = x + (m : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hm
      linarith
    rw [hxy, hf_per x m]
  have hg_cont : Continuous g := continuous_quot_lift _ hf_cont
  have hcomp : (fun z : Circle ↦ f (circleLift z)) = g ∘ e.symm := by
    ext z
    have hmk : e (QuotientAddGroup.mk (circleLift z)) = z := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      have harg : (2 * Real.pi / 1) * circleLift z = 2 * Real.pi * circleLift z := by ring
      rw [harg]
      exact circleExp_two_pi_mul_circleLift z
    have hsymm : e.symm z = QuotientAddGroup.mk (circleLift z) := by
      rw [Homeomorph.symm_apply_eq]
      exact hmk.symm
    change f (circleLift z) = g (e.symm z)
    rw [hsymm]
    rfl
  rw [hcomp]
  exact hg_cont.comp e.symm.continuous

/-- The coordinatewise quotient map `(Fin d → ℝ) → (Fin d → AddCircle 1)` is an open quotient
map. -/
theorem isOpenQuotientMap_pi_addCircleMk (d : ℕ) :
    IsOpenQuotientMap (fun (x : Fin d → ℝ) (i : Fin d) ↦
      (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ))) := by
  refine ⟨?_, continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i), ?_⟩
  · intro y
    have hsurj : ∀ i : Fin d, ∃ x : ℝ, (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = y i :=
      fun i ↦ QuotientAddGroup.mk_surjective (y i)
    choose x hx using hsurj
    exact ⟨x, funext hx⟩
  · intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hxU, rfl⟩
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, V, hV, hsub⟩ := hU x hxU
    refine ⟨Set.pi I fun i ↦ QuotientAddGroup.mk '' V i, ?_, ?_, ?_⟩
    · rintro y hy
      have hchoose : ∀ i : Fin d, ∃ z : ℝ,
          (QuotientAddGroup.mk z : AddCircle (1 : ℝ)) = y i ∧ (i ∈ I → z ∈ V i) := fun i ↦ by
        by_cases hi : i ∈ I
        · obtain ⟨z, hzV, hzy⟩ := hy i hi
          exact ⟨z, hzy, fun _ ↦ hzV⟩
        · obtain ⟨z, hzy⟩ := QuotientAddGroup.mk_surjective (y i)
          exact ⟨z, hzy, fun h ↦ absurd h hi⟩
      choose z hz_eq hzV using hchoose
      exact ⟨z, hsub fun i hi ↦ hzV i hi, funext hz_eq⟩
    · exact isOpen_set_pi I.finite_toSet fun i hi ↦
        QuotientAddGroup.isOpenMap_coe _ (hV i hi).1
    · intro i hi
      exact ⟨x i, (hV i hi).2, rfl⟩

/-- Multi-dimensional continuity on `(Fin d → Circle) × ℝ` of any continuous $\mathbb{Z}^d$-periodic
function `f : (Fin d → ℝ) × ℝ → α` composed with coordinatewise `circleLift`. -/
theorem continuous_comp_pi_circleLift_prod_of_torusPeriodic {d : ℕ} {α : Type*}
    [TopologicalSpace α] {f : (Fin d → ℝ) × ℝ → α} (hf_cont : Continuous f)
    (hf_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
      f (x + fun i ↦ (m i : ℝ), t) = f (x, t)) :
    Continuous (fun p : (Fin d → Circle) × ℝ ↦ f (fun i ↦ circleLift (p.1 i), p.2)) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let qMap : (Fin d → ℝ) × ℝ → (Fin d → AddCircle (1 : ℝ)) × ℝ :=
    fun p ↦ (fun i ↦ QuotientAddGroup.mk (p.1 i), p.2)
  have hq_quot : IsOpenQuotientMap qMap :=
    (isOpenQuotientMap_pi_addCircleMk d).prodMap IsOpenQuotientMap.id
  let liftFun : (Fin d → AddCircle (1 : ℝ)) × ℝ → α :=
    fun p ↦ f (fun i ↦ circleLift (e (p.1 i)), p.2)
  have hlift_eq : liftFun ∘ qMap = f := by
    funext ⟨x, t⟩
    change f (fun i ↦ circleLift (e (QuotientAddGroup.mk (x i))), t) = f (x, t)
    have hex : ∀ i : Fin d, ∃ m : ℤ, circleLift (e (QuotientAddGroup.mk (x i))) = x i + m := by
      intro i
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have he_eq : e (QuotientAddGroup.mk (x i)) = Circle.exp (2 * Real.pi * x i) := by
        rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
        congr 1; ring
      have hexp : Circle.exp (2 * Real.pi * circleLift (e (QuotientAddGroup.mk (x i)))) =
          Circle.exp (2 * Real.pi * x i) := by
        rw [circleExp_two_pi_mul_circleLift, he_eq]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
      exact ⟨m, mul_left_cancel₀ hpi (by linarith)⟩
    choose m hm using hex
    have hvec : (fun i ↦ circleLift (e (QuotientAddGroup.mk (x i)))) = x + fun i ↦ (m i : ℝ) :=
      funext hm
    rw [hvec]
    exact hf_per x m t
  have hlift_cont : Continuous liftFun := by
    rw [← hq_quot.continuous_comp_iff, hlift_eq]
    exact hf_cont
  let eProd : (Fin d → Circle) × ℝ ≃ₜ (Fin d → AddCircle (1 : ℝ)) × ℝ :=
    (Homeomorph.piCongrRight fun _ ↦ e.symm).prodCongr (Homeomorph.refl ℝ)
  have hcomp : (fun p : (Fin d → Circle) × ℝ ↦ f (fun i ↦ circleLift (p.1 i), p.2)) =
      liftFun ∘ eProd := by
    funext p
    simp [liftFun, eProd]
  rw [hcomp]
  exact hlift_cont.comp eProd.continuous

end CircleLift

/-! ### 2. Character tuples and stage pullbacks -/

section StagePullback

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Stage index type for Bruhat–Schwartz spaces on a modulated LCA group `M`:
a finite tuple of continuous characters $\rho : \mathrm{Fin}\,d \to \widehat{G_1}$. -/
abbrev CharTuple (M : ModulatedLCA G) :=
  Σ d : ℕ, Fin d → PontryaginDual M.normOne

end StagePullback

end PeriodicSchauder

namespace PaperLib.PeriodicSchauder.ModulatedLCA

section

open _root_.PeriodicSchauder

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedLCA G)

/-- The lifted torus-times-line coordinate map $G \to \mathbb{R}^d \times \mathbb{R}$ associated to
a character tuple $\rho : \mathrm{Fin}\,d \to \widehat{G_1}$. -/
def charCoords {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne) (g : G) :
    (Fin d → ℝ) × ℝ :=
  (fun i ↦ circleLift (ρ i (M.projNormOne g)), M.logNorm g)

@[simp]
theorem charCoords_fst {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne) (g : G) :
    (M.charCoords ρ g).1 = fun i ↦ circleLift (ρ i (M.projNormOne g)) := rfl

@[simp]
theorem charCoords_snd {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne) (g : G) :
    (M.charCoords ρ g).2 = M.logNorm g := rfl

/-- The twist angle $\theta_\rho(\gamma) \in \mathbb{R}^d$ associated to a character tuple $\rho$
and an element $\gamma \in G$. -/
def charTwist {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne) (γ : G) : Fin d → ℝ :=
  fun i ↦ circleLift (ρ i (M.projNormOne γ))

@[simp]
theorem charTwist_apply {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne) (γ : G) (i : Fin d) :
    M.charTwist ρ γ i = circleLift (ρ i (M.projNormOne γ)) := rfl

/-- Integer-shift additivity of `charCoords` under multiplication in $G$. -/
theorem exists_int_charCoords_mul {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne) (g h : G) :
    ∃ m : Fin d → ℤ,
      M.charCoords ρ (g * h) =
        ((M.charCoords ρ g).1 + (M.charCoords ρ h).1 + fun i ↦ (m i : ℝ),
          M.logNorm g + M.logNorm h) := by
  have hex : ∀ i : Fin d, ∃ m : ℤ,
      circleLift (ρ i (M.projNormOne (g * h))) =
        circleLift (ρ i (M.projNormOne g)) + circleLift (ρ i (M.projNormOne h)) + m := by
    intro i
    rw [M.projNormOne_mul, map_mul]
    exact exists_int_circleLift_mul _ _
  choose m hm using hex
  refine ⟨m, Prod.ext (funext hm) (M.logNorm_mul g h)⟩

/-- Pullback of any $\mathbb{Z}^d$-periodic function $f : (\mathrm{Fin}\,d \to \mathbb{R}) \times
\mathbb{R} \to \mathbb{C}$ to $G$ satisfies the exact twisted-translation law under multiplication
by $h \in G$. -/
theorem pullback_mul_of_torusPeriodic {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne)
    {f : (Fin d → ℝ) × ℝ → ℂ}
    (hf_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
      f (x + fun i ↦ (m i : ℝ), t) = f (x, t))
    (g h : G) :
    f (M.charCoords ρ (g * h)) =
      f ((M.charCoords ρ g).1 + (M.charCoords ρ h).1, M.logNorm g + M.logNorm h) := by
  obtain ⟨m, hm⟩ := M.exists_int_charCoords_mul ρ g h
  rw [hm]
  exact hf_per _ m _

/-- Pullback of a $\mathbb{Z}^d$-periodic function under multiplication by $\gamma^k$ ($k \in
\mathbb{Z}$) equals evaluation at $(x + k \theta_\rho(\gamma), t + k a_\gamma)$. -/
theorem pullback_mul_zpow_of_torusPeriodic {d : ℕ} (ρ : Fin d → PontryaginDual M.normOne)
    {f : (Fin d → ℝ) × ℝ → ℂ}
    (hf_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
      f (x + fun i ↦ (m i : ℝ), t) = f (x, t))
    (g γ : G) (k : ℤ) :
    f (M.charCoords ρ (g * γ ^ k)) =
      f ((M.charCoords ρ g).1 + (k : ℝ) • M.charTwist ρ γ,
        M.logNorm g + (k : ℝ) * M.logPeriod γ) := by
  have hex : ∀ i : Fin d, ∃ m : ℤ,
      circleLift (ρ i (M.projNormOne (g * γ ^ k))) =
        circleLift (ρ i (M.projNormOne g)) + (k : ℝ) * M.charTwist ρ γ i + m := by
    intro i
    rw [M.projNormOne_mul, M.projNormOne_zpow, map_mul, map_zpow]
    obtain ⟨m₁, hm₁⟩ := exists_int_circleLift_mul (ρ i (M.projNormOne g))
      ((ρ i (M.projNormOne γ)) ^ k)
    obtain ⟨m₂, hm₂⟩ := exists_int_circleLift_zpow (ρ i (M.projNormOne γ)) k
    refine ⟨m₁ + m₂, ?_⟩
    rw [hm₁, hm₂]
    dsimp only [charTwist]
    push_cast; ring
  choose m hm using hex
  have hlog : M.logNorm (g * γ ^ k) = M.logNorm g + (k : ℝ) * M.logPeriod γ := by
    rw [M.logNorm_mul, M.logNorm_zpow]; rfl
  have hcoords : M.charCoords ρ (g * γ ^ k) =
      ((M.charCoords ρ g).1 + (k : ℝ) • M.charTwist ρ γ + fun i ↦ (m i : ℝ),
        M.logNorm g + (k : ℝ) * M.logPeriod γ) := by
    refine Prod.ext (funext fun i ↦ ?_) hlog
    simpa [charCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hm i
  rw [hcoords]
  exact hf_per _ m _

/-- Continuity on $G$ of the pullback of any continuous $\mathbb{Z}^d$-periodic function on
$\mathbb{R}^d \times \mathbb{R}$. -/
theorem continuous_pullback_of_torusPeriodic {d : ℕ} {α : Type*} [TopologicalSpace α]
    (ρ : Fin d → PontryaginDual M.normOne) {f : (Fin d → ℝ) × ℝ → α} (hf_cont : Continuous f)
    (hf_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
      f (x + fun i ↦ (m i : ℝ), t) = f (x, t)) :
    Continuous (fun g : G ↦ f (M.charCoords ρ g)) := by
  have h1 := continuous_comp_pi_circleLift_prod_of_torusPeriodic hf_cont hf_per
  have h2 : Continuous (fun g : G ↦ (fun i : Fin d ↦ ρ i (M.projNormOne g), M.logNorm g)) :=
    (continuous_pi fun i ↦ (ρ i).continuous.comp M.continuous_projNormOne).prodMk
      M.continuous_logNorm
  exact h1.comp h2

end

end PaperLib.PeriodicSchauder.ModulatedLCA

namespace PeriodicSchauder

open PaperLib.PeriodicSchauder

/-! ### 3. Bruhat–Schwartz spaces $\mathcal{S}_I(G)$, $\mathcal{S}_E(G)$, and $\mathcal{S}(G)$ -/

section ModulatedExpSchwartz

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The space $\mathcal{S}_I(G)$ of $I$-exponentially decaying Schwartz–Bruhat functions on an
$\mathbb{R}_{>0}$-modulated LCA group $G \simeq_t G_1 \times \mathbb{R}$: functions on $G$ that
pull back from a smooth torus-times-line stage `TorusExpSchwartz d I` along a finite tuple of
continuous characters of the compact norm-one subgroup $G_1$. -/
structure ModulatedExpSchwartz (M : ModulatedLCA G) (I : Set ℝ) where
  /-- Underlying complex-valued function on $G$. -/
  toFun : G → ℂ
  /-- Existence of a finite character-tuple stage factorization. -/
  exists_stage' : ∃ (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I),
    ∀ g : G, toFun g = F (M.charCoords ρ.2 g)

/-- The entire exponentially decaying Schwartz–Bruhat space $\mathcal{S}_E(G) =
\mathcal{S}_{\mathbb{R}}(G)$. -/
abbrev ModulatedEntireSchwartz (M : ModulatedLCA G) :=
  ModulatedExpSchwartz M Set.univ

/-- The classical Schwartz–Bruhat space $\mathcal{S}(G) = \mathcal{S}_{\{0\}}(G)$. -/
abbrev ModulatedSchwartz (M : ModulatedLCA G) :=
  ModulatedExpSchwartz M ({0} : Set ℝ)

namespace ModulatedExpSchwartz

variable {M : ModulatedLCA G} {I : Set ℝ}

instance : FunLike (ModulatedExpSchwartz M I) G ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; cases h; rfl

@[ext]
theorem ext {φ ψ : ModulatedExpSchwartz M I} (h : ∀ g : G, φ g = ψ g) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Helper unfolding `exists_stage'` with `DFunLike` coercion. -/
theorem exists_stage (φ : ModulatedExpSchwartz M I) :
    ∃ (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I),
      ∀ g : G, φ g = F (M.charCoords ρ.2 g) :=
  φ.exists_stage'

theorem continuous (φ : ModulatedExpSchwartz M I) : Continuous (φ : G → ℂ) := by
  obtain ⟨ρ, F, hF⟩ := φ.exists_stage
  have hEq : (φ : G → ℂ) = fun g ↦ F (M.charCoords ρ.2 g) := funext hF
  rw [hEq]
  exact M.continuous_pullback_of_torusPeriodic ρ.2 F.continuous F.torusPeriodic

/-- Construct an element of $\mathcal{S}_I(G)$ by pulling back a stage function along $\rho$. -/
def ofStage (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I) : ModulatedExpSchwartz M I where
  toFun g := F (M.charCoords ρ.2 g)
  exists_stage' := ⟨ρ, F, fun _ ↦ rfl⟩

@[simp]
theorem ofStage_apply (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I) (g : G) :
    ofStage (M := M) ρ F g = F (M.charCoords ρ.2 g) := rfl

instance : Zero (ModulatedExpSchwartz M I) where
  zero :=
    { toFun := 0
      exists_stage' := ⟨⟨0, Fin.elim0⟩, 0, fun _ ↦ rfl⟩ }

@[simp] theorem coe_zero : ((0 : ModulatedExpSchwartz M I) : G → ℂ) = 0 := rfl

@[simp] theorem zero_apply (g : G) : (0 : ModulatedExpSchwartz M I) g = 0 := rfl

instance : Add (ModulatedExpSchwartz M I) where
  add φ ψ :=
    { toFun := fun g ↦ φ g + ψ g
      exists_stage' := by
        obtain ⟨⟨d₁, ρ₁⟩, F₁, hF₁⟩ := φ.exists_stage
        obtain ⟨⟨d₂, ρ₂⟩, F₂, hF₂⟩ := ψ.exists_stage
        let ρ : Fin (d₁ + d₂) → PontryaginDual M.normOne := Fin.append ρ₁ ρ₂
        let F : TorusExpSchwartz (d₁ + d₂) I :=
          TorusExpSchwartz.compIndexCLM (Fin.castAdd d₂) F₁ +
          TorusExpSchwartz.compIndexCLM (Fin.natAdd d₁) F₂
        refine ⟨⟨d₁ + d₂, ρ⟩, F, fun g ↦ ?_⟩
        rw [hF₁ g, hF₂ g]
        change F₁ (M.charCoords ρ₁ g) + F₂ (M.charCoords ρ₂ g) =
          F₁ (fun i ↦ (M.charCoords ρ g).1 (Fin.castAdd d₂ i), (M.charCoords ρ g).2) +
          F₂ (fun i ↦ (M.charCoords ρ g).1 (Fin.natAdd d₁ i), (M.charCoords ρ g).2)
        have h1 : (fun i ↦ (M.charCoords ρ g).1 (Fin.castAdd d₂ i)) = (M.charCoords ρ₁ g).1 := by
          ext i; simp [ModulatedLCA.charCoords, ρ, Fin.append_left]
        have h2 : (fun i ↦ (M.charCoords ρ g).1 (Fin.natAdd d₁ i)) = (M.charCoords ρ₂ g).1 := by
          ext i; simp [ModulatedLCA.charCoords, ρ, Fin.append_right]
        rw [h1, h2]; rfl }

@[simp] theorem add_apply (φ ψ : ModulatedExpSchwartz M I) (g : G) :
    (φ + ψ) g = φ g + ψ g := rfl

instance : Neg (ModulatedExpSchwartz M I) where
  neg φ :=
    { toFun := fun g ↦ -φ g
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := φ.exists_stage
        exact ⟨ρ, -F, fun g ↦ by simp [hF g]⟩ }

@[simp] theorem neg_apply (φ : ModulatedExpSchwartz M I) (g : G) : (-φ) g = -φ g := rfl

instance : Sub (ModulatedExpSchwartz M I) where
  sub φ ψ :=
    { toFun := fun g ↦ φ g - ψ g
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := (φ + -ψ).exists_stage
        refine ⟨ρ, F, fun g ↦ ?_⟩
        simpa [sub_eq_add_neg] using hF g }

@[simp] theorem sub_apply (φ ψ : ModulatedExpSchwartz M I) (g : G) :
    (φ - ψ) g = φ g - ψ g := rfl

instance : SMul ℂ (ModulatedExpSchwartz M I) where
  smul c φ :=
    { toFun := fun g ↦ c * φ g
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := φ.exists_stage
        exact ⟨ρ, c • F, fun g ↦ by simp [hF g]⟩ }

@[simp] theorem smul_apply (c : ℂ) (φ : ModulatedExpSchwartz M I) (g : G) :
    (c • φ) g = c * φ g := rfl

instance : SMul ℝ (ModulatedExpSchwartz M I) where
  smul r φ := (r : ℂ) • φ

@[simp] theorem real_smul_apply (r : ℝ) (φ : ModulatedExpSchwartz M I) (g : G) :
    (r • φ) g = (r : ℂ) * φ g := rfl

instance : AddCommGroup (ModulatedExpSchwartz M I) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (ModulatedExpSchwartz M I) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

instance : Module ℝ (ModulatedExpSchwartz M I) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower ℝ ℂ (ModulatedExpSchwartz M I) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]

/-- The $\mathbb{C}$-linear stage map `TorusExpSchwartz ρ.1 I →ₗ[ℂ] ModulatedExpSchwartz M I`. -/
def stageLinearMap (M : ModulatedLCA G) (I : Set ℝ) (ρ : CharTuple M) :
    TorusExpSchwartz ρ.1 I →ₗ[ℂ] ModulatedExpSchwartz M I where
  toFun := ofStage ρ
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp]
theorem stageLinearMap_apply (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I) (g : G) :
    stageLinearMap M I ρ F g = F (M.charCoords ρ.2 g) := rfl

/-- The canonical locally convex inductive-limit topology on `ModulatedExpSchwartz M I`,
defined as the finest locally convex vector topology making all stage maps
`stageLinearMap M I ρ` continuous. -/
instance instTopologicalSpace : TopologicalSpace (ModulatedExpSchwartz M I) :=
  TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
    (stageLinearMap M I ρ).restrictScalars ℝ

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ModulatedExpSchwartz M I) :=
  inferInstanceAs (@IsTopologicalAddGroup (ModulatedExpSchwartz M I)
    (TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
      (stageLinearMap M I ρ).restrictScalars ℝ) _)

instance instContinuousSMulReal : ContinuousSMul ℝ (ModulatedExpSchwartz M I) :=
  inferInstanceAs (@ContinuousSMul ℝ (ModulatedExpSchwartz M I) _ _
    (TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
      (stageLinearMap M I ρ).restrictScalars ℝ))

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ModulatedExpSchwartz M I) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (ModulatedExpSchwartz M I) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
      (stageLinearMap M I ρ).restrictScalars ℝ))

instance instContinuousSMulComplex : ContinuousSMul ℂ (ModulatedExpSchwartz M I) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (stageLinearMap M I)

/-- Each stage map is continuous into `ModulatedExpSchwartz M I`. -/
def stageCLM (M : ModulatedLCA G) (I : Set ℝ) (ρ : CharTuple M) :
    TorusExpSchwartz ρ.1 I →L[ℂ] ModulatedExpSchwartz M I where
  toLinearMap := stageLinearMap M I ρ
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun ρ' : CharTuple M ↦ (stageLinearMap M I ρ').restrictScalars ℝ) ρ

@[simp]
theorem stageCLM_apply (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I) (g : G) :
    stageCLM M I ρ F g = F (M.charCoords ρ.2 g) := rfl

/-- Universal property of the inductive-limit topology on `ModulatedExpSchwartz M I`: a
$\mathbb{C}$-linear map into any locally convex real TVS is continuous iff its composition with
every stage map is continuous. -/
def liftCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (L : ModulatedExpSchwartz M I →ₗ[ℂ] E)
    (hL : ∀ ρ : CharTuple M, Continuous (L ∘ stageLinearMap M I ρ)) :
    ModulatedExpSchwartz M I →L[ℂ] E where
  toLinearMap := L
  cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun ρ : CharTuple M ↦ (stageLinearMap M I ρ).restrictScalars ℝ) L).2 hL

@[simp]
theorem liftCLM_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (L : ModulatedExpSchwartz M I →ₗ[ℂ] E)
    (hL : ∀ ρ : CharTuple M, Continuous (L ∘ stageLinearMap M I ρ))
    (φ : ModulatedExpSchwartz M I) :
    liftCLM L hL φ = L φ := rfl

/-- Point evaluation $\phi \mapsto \phi(g)$ is continuous on `ModulatedExpSchwartz M I` whenever
$I$ is nonempty. -/
def evalCLM (hI : I.Nonempty) (g : G) : ModulatedExpSchwartz M I →L[ℂ] ℂ :=
  liftCLM
    { toFun := fun φ ↦ φ g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun ρ ↦ by
      obtain ⟨σ₀, hσ₀⟩ := hI
      let Lstage : TorusExpSchwartz ρ.1 I →ₗ[ℂ] ℂ :=
        { toFun := fun F ↦ F (M.charCoords ρ.2 g)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hcont : Continuous Lstage := by
        refine WithSeminorms.continuous_of_isBounded (TorusExpSchwartz.withSeminorms ρ.1 I)
          (norm_withSeminorms ℂ ℂ) Lstage fun _ ↦ ?_
        let C : ℝ≥0 := ⟨Real.exp (-((σ₀ : ℝ) * M.logNorm g)), by positivity⟩
        refine ⟨{(⟨σ₀, hσ₀⟩, 0, 0)}, C, ?_⟩
        rw [Finset.sup_singleton]
        intro F
        change ‖F (M.charCoords ρ.2 g)‖ ≤
          Real.exp (-((σ₀ : ℝ) * M.logNorm g)) * TorusExpSchwartz.seminorm ⟨σ₀, hσ₀⟩ 0 0 F
        have hle := TorusExpSchwartz.le_seminorm ⟨σ₀, hσ₀⟩ 0 0 F (M.charCoords ρ.2 g)
        simp only [pow_zero, mul_one, norm_iteratedFDeriv_zero] at hle
        change Real.exp (σ₀ * M.logNorm g) * ‖F (M.charCoords ρ.2 g)‖ ≤
          TorusExpSchwartz.seminorm ⟨σ₀, hσ₀⟩ 0 0 F at hle
        calc ‖F (M.charCoords ρ.2 g)‖
            = Real.exp (-(σ₀ * M.logNorm g)) *
                (Real.exp (σ₀ * M.logNorm g) * ‖F (M.charCoords ρ.2 g)‖) := by
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-(σ₀ * M.logNorm g)) *
                TorusExpSchwartz.seminorm ⟨σ₀, hσ₀⟩ 0 0 F := by gcongr
      exact hcont

@[simp]
theorem evalCLM_apply (hI : I.Nonempty) (g : G) (φ : ModulatedExpSchwartz M I) :
    evalCLM (M := M) (I := I) hI g φ = φ g := rfl

/-- Whenever $I$ is nonempty, `ModulatedExpSchwartz M I` is Hausdorff (`T2Space`), since continuous
point evaluations separate points. -/
theorem t2Space_of_nonempty (hI : I.Nonempty) : T2Space (ModulatedExpSchwartz M I) := by
  refine T2Space.of_injective_continuous (f := fun (φ : ModulatedExpSchwartz M I) (g : G) ↦ φ g)
    (fun φ ψ h ↦ ext fun g ↦ congrFun h g) ?_
  exact continuous_pi fun g ↦ (evalCLM (M := M) hI g).continuous

instance instT2SpaceEntire : T2Space (ModulatedEntireSchwartz M) :=
  t2Space_of_nonempty Set.univ_nonempty

instance instT2SpaceSchwartz : T2Space (ModulatedSchwartz M) :=
  t2Space_of_nonempty (Set.singleton_nonempty 0)

/-- Monotonicity inclusion $\mathcal{S}_J(G) \to \mathcal{S}_I(G)$ for $I \subseteq J$. -/
def inclCLM {I J : Set ℝ} (hIJ : I ⊆ J) :
    ModulatedExpSchwartz M J →L[ℂ] ModulatedExpSchwartz M I :=
  let toFunIncl (φ : ModulatedExpSchwartz M J) : ModulatedExpSchwartz M I :=
    { toFun := φ
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := φ.exists_stage
        exact ⟨ρ, TorusExpSchwartz.inclCLM hIJ F, hF⟩ }
  liftCLM
    { toFun := toFunIncl
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    fun ρ ↦ by
      have hcomp : toFunIncl ∘ stageLinearMap M J ρ =
          stageCLM M I ρ ∘ TorusExpSchwartz.inclCLM hIJ := by
        ext F g; rfl
      change Continuous (toFunIncl ∘ stageLinearMap M J ρ)
      rw [hcomp]
      exact (stageCLM M I ρ).continuous.comp (TorusExpSchwartz.inclCLM hIJ).continuous

@[simp]
theorem inclCLM_apply {I J : Set ℝ} (hIJ : I ⊆ J) (φ : ModulatedExpSchwartz M J) (g : G) :
    inclCLM hIJ φ g = φ g := rfl

/-- Injectivity of the monotonicity inclusion `ModulatedExpSchwartz.inclCLM`. -/
theorem inclCLM_injective {I J : Set ℝ} (hIJ : I ⊆ J) :
    Function.Injective (inclCLM (M := M) hIJ) :=
  fun _ _ h ↦ ext fun g ↦ congrArg (fun u : ModulatedExpSchwartz M I ↦ u g) h

/-- Composition law for monotonicity inclusions `inclCLM`. -/
theorem inclCLM_comp_inclCLM {I J K : Set ℝ} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (inclCLM (M := M) hIJ).comp (inclCLM hJK) = inclCLM (hIJ.trans hJK) := by
  ext φ g; rfl

/-- Canonical continuous linear inclusion $\mathcal{S}_E(G) \to \mathcal{S}_I(G)$. -/
def ofEntireCLM (I : Set ℝ) : ModulatedEntireSchwartz M →L[ℂ] ModulatedExpSchwartz M I :=
  inclCLM (Set.subset_univ I)

@[simp]
theorem ofEntireCLM_apply (I : Set ℝ) (φ : ModulatedEntireSchwartz M) (g : G) :
    ofEntireCLM I φ g = φ g := rfl

/-- Injectivity of `ofEntireCLM I`. -/
theorem ofEntireCLM_injective (I : Set ℝ) :
    Function.Injective (ofEntireCLM (M := M) I) :=
  inclCLM_injective _

/-- Canonical continuous linear inclusion $\mathcal{S}_I(G) \to \mathcal{S}(G)$ when $0 \in I$. -/
def toSchwartzCLM (h0 : (0 : ℝ) ∈ I) : ModulatedExpSchwartz M I →L[ℂ] ModulatedSchwartz M :=
  inclCLM (Set.singleton_subset_iff.mpr h0)

@[simp]
theorem toSchwartzCLM_apply (h0 : (0 : ℝ) ∈ I) (φ : ModulatedExpSchwartz M I) (g : G) :
    toSchwartzCLM h0 φ g = φ g := rfl

/-- Injectivity of `toSchwartzCLM h0`. -/
theorem toSchwartzCLM_injective (h0 : (0 : ℝ) ∈ I) :
    Function.Injective (toSchwartzCLM (M := M) h0) :=
  inclCLM_injective _

/-- Factorization of $\mathcal{S}_E(G) \hookrightarrow \mathcal{S}(G)$ through
$\mathcal{S}_I(G)$. -/
theorem toSchwartzCLM_comp_ofEntireCLM (h0 : (0 : ℝ) ∈ I) :
    (toSchwartzCLM (M := M) h0).comp (ofEntireCLM I) = ofEntireCLM ({0} : Set ℝ) := by
  ext φ g; rfl

/-- Density of $\mathcal{S}_E(G)$ in $\mathcal{S}_I(G)$ for every $I \subseteq \mathbb{R}$,
inherited stage-by-stage from `TorusExpSchwartz.denseRange_inclCLM_univ`. -/
theorem denseRange_ofEntireCLM (I : Set ℝ) :
    DenseRange (ofEntireCLM (M := M) I) := by
  intro φ
  obtain ⟨ρ, F, hF⟩ := φ.exists_stage
  have hφ_eq : φ = stageCLM M I ρ F := ext hF
  rw [hφ_eq]
  have hF_cl : F ∈ closure (Set.range (TorusExpSchwartz.inclCLM (d := ρ.1) (Set.subset_univ I))) :=
    TorusExpSchwartz.denseRange_inclCLM_univ I F
  have himg := image_closure_subset_closure_image (stageCLM M I ρ).continuous ⟨F, hF_cl, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨F₀, rfl⟩, rfl⟩
  refine ⟨stageCLM M Set.univ ρ F₀, ext fun g ↦ rfl⟩

/-- Group translation $(T_h \phi)(g) = \phi(g \cdot h)$ as a continuous linear operator on
$\mathcal{S}_I(G)$. -/
def translateCLM (h : G) : ModulatedExpSchwartz M I →L[ℂ] ModulatedExpSchwartz M I :=
  let toFunTr (φ : ModulatedExpSchwartz M I) : ModulatedExpSchwartz M I :=
    { toFun := fun g ↦ φ (g * h)
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := φ.exists_stage
        refine ⟨ρ, TorusExpSchwartz.translateCLM (M.charTwist ρ.2 h) (M.logNorm h) F,
          fun g ↦ ?_⟩
        rw [hF (g * h)]
        exact M.pullback_mul_of_torusPeriodic ρ.2 F.torusPeriodic g h }
  liftCLM
    { toFun := toFunTr
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    fun ρ ↦ by
      have hcomp : toFunTr ∘ stageLinearMap M I ρ =
          stageCLM M I ρ ∘ TorusExpSchwartz.translateCLM (M.charTwist ρ.2 h) (M.logNorm h) := by
        ext F g
        exact M.pullback_mul_of_torusPeriodic ρ.2 F.torusPeriodic g h
      change Continuous (toFunTr ∘ stageLinearMap M I ρ)
      rw [hcomp]
      exact (stageCLM M I ρ).continuous.comp (TorusExpSchwartz.translateCLM _ _).continuous

@[simp]
theorem translateCLM_apply (h : G) (φ : ModulatedExpSchwartz M I) (g : G) :
    translateCLM (M := M) (I := I) h φ g = φ (g * h) := rfl

/-- Commutativity of group translations on $\mathcal{S}_I(G)$. -/
theorem translateCLM_comm (h₁ h₂ : G) (φ : ModulatedExpSchwartz M I) :
    translateCLM h₁ (translateCLM h₂ φ) = translateCLM h₂ (translateCLM h₁ φ) := by
  ext g
  simp [mul_assoc, mul_comm h₁ h₂]

/-- Group translation commutes with monotonicity inclusions `inclCLM`. -/
theorem inclCLM_translateCLM {I J : Set ℝ} (hIJ : I ⊆ J) (h : G)
    (φ : ModulatedExpSchwartz M J) :
    inclCLM hIJ (translateCLM h φ) = translateCLM h (inclCLM hIJ φ) := by
  ext g; rfl

/-- The difference operator $(P_\gamma \phi)(g) = \phi(g) - \phi(g \cdot \gamma)$ on
$\mathcal{S}_I(G)$ (note that $G$ is abelian, so $g \cdot \gamma = \gamma \cdot g$). -/
def diffOpCLM (γ : G) : ModulatedExpSchwartz M I →L[ℂ] ModulatedExpSchwartz M I :=
  ContinuousLinearMap.id ℂ (ModulatedExpSchwartz M I) - translateCLM γ

@[simp]
theorem diffOpCLM_apply (γ : G) (φ : ModulatedExpSchwartz M I) (g : G) :
    diffOpCLM (M := M) (I := I) γ φ g = φ g - φ (g * γ) := rfl

/-- Left-multiplication formula for `diffOpCLM` using commutativity of $G$. -/
theorem diffOpCLM_apply_left (γ : G) (φ : ModulatedExpSchwartz M I) (g : G) :
    diffOpCLM (M := M) (I := I) γ φ g = φ g - φ (γ * g) := by
  simp [mul_comm]

/-- Intertwining of `diffOpCLM` with stage pullbacks `stageCLM`. -/
theorem diffOpCLM_stageCLM (γ : G) (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I) :
    diffOpCLM (M := M) γ (stageCLM M I ρ F) =
      stageCLM M I ρ (TorusExpSchwartz.diffOpCLM (M.charTwist ρ.2 γ) (M.logPeriod γ) F) := by
  ext g
  simp only [diffOpCLM_apply, stageCLM_apply, TorusExpSchwartz.diffOpCLM_apply]
  congr 1
  exact M.pullback_mul_of_torusPeriodic ρ.2 F.torusPeriodic g γ

/-- Difference operator $P_\gamma$ commutes with monotonicity inclusions `inclCLM`. -/
theorem inclCLM_diffOpCLM {I J : Set ℝ} (hIJ : I ⊆ J) (γ : G)
    (φ : ModulatedExpSchwartz M J) :
    inclCLM hIJ (diffOpCLM γ φ) = diffOpCLM γ (inclCLM hIJ φ) := by
  ext g; rfl

end ModulatedExpSchwartz

end ModulatedExpSchwartz

end PeriodicSchauder
