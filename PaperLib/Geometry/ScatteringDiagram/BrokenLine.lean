module

public import TauCeti.Algebra.PositiveDegrees.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Basic
public import TauCeti.Geometry.ScatteringDiagram.SingularSupport

/-!
# Piecewise-Linear Broken Lines, Scattering Bends, and Theta Functions

Combinatorial and piecewise-affine broken lines, tangential wall-crossing operators on monoid
algebras, perpendicular momentum conservation, positive-degree bend bounds, empty-diagram rigidity,
and exact single-wall transport of theta functions in an integral-lattice vector space.

## Main declarations

* `TauCeti.activeWallSupport`, `TauCeti.activeSingularSupport`, `TauCeti.IsTangentialWallOperator`.
* `TauCeti.BrokenLine` (`initialExponent`, `terminalExponent`, `initialCoeff`, `terminalCoeff`,
  `endpoint`, `terminalMonomial`, `extendedTime`, `IsGenuineBend`, `genuineBendCount`,
  `SatisfiesContinuity`, `trajectory`, `IsScatteringBrokenLine`) and `TauCeti.thetaSum`.
* `TauCeti.BrokenLine` properties: `existsUnique_exponent_jump_of_isScatteringBrokenLine`,
  `realCharacter_neg_velocity_succ_eq`, `realCharacter_neg_velocity_succ_ne_zero`,
  `degree_exponent_castSucc_le_succ`, `degree_exponent_castSucc_add_one_le_of_isGenuineBend`,
  `degree_initialExponent_add_genuineBendCount_le`, `straight`, `singleWallCross`,
  `genuineBendCount_le_sub_degree_initialExponent`, `isScatteringBrokenLine_empty_iff_eq_straight`,
  `setOf_isScatteringBrokenLine_singleWall_pos`, `setOf_isScatteringBrokenLine_singleWall_neg`.
* `TauCeti.thetaSum_singleton_straight`, `TauCeti.singleWallBreakTime`,
  `TauCeti.singleWallBrokenLines`, `TauCeti.thetaSum_singleWallBrokenLines_eq`,
  `TauCeti.thetaSum_singleWallBrokenLines_eq_map_straight`,
  `TauCeti.exists_planar_singleWall_unbent_and_genuineBend`.
-/

public section
open Set
namespace TauCeti

/-! ### Active wall loci and tangential wall-crossing operators -/

section WallOperators
variable {R Γ Λ V J : Type*}
/-- Union of the wall carriers indexed by `active`. -/
def activeWallSupport (active : Finset J) (D : J → Set V) : Set V := ⋃ j ∈ active, D j

/-- Definitional expansion of `activeWallSupport`. -/
theorem activeWallSupport_def (active : Finset J) (D : J → Set V) :
    activeWallSupport active D = ⋃ j ∈ active, D j := by rfl

/-- Membership characterization for `activeWallSupport`. -/
@[simp, grind =] theorem mem_activeWallSupport {active : Finset J} {D : J → Set V} {p : V} :
    p ∈ activeWallSupport active D ↔ ∃ j ∈ active, p ∈ D j := by simp [activeWallSupport]

/-- Empty active wall index set has empty wall support. -/
@[simp, grind =] theorem activeWallSupport_empty (D : J → Set V) :
    activeWallSupport (∅ : Finset J) D = ∅ := by simp [activeWallSupport]

/-- Singleton active wall index set `{j₀}` has wall support `D j₀`. -/
@[simp, grind =] theorem activeWallSupport_singleton (j₀ : J) (D : J → Set V) :
    activeWallSupport ({j₀} : Finset J) D = D j₀ := by ext p; simp [activeWallSupport]

section Normed
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Singular support of the active wall subfamily `j : active ↦ D j.1`. -/
def activeSingularSupport (active : Finset J) (D : J → Set V) : Set V :=
  singularSupport (fun j : active ↦ D j.1)

/-- Definitional expansion of `activeSingularSupport`. -/
theorem activeSingularSupport_def (active : Finset J) (D : J → Set V) :
    activeSingularSupport active D = singularSupport (fun j : active ↦ D j.1) := by rfl

/-- Membership characterization for `activeSingularSupport`. -/
@[simp, grind =] theorem mem_activeSingularSupport {active : Finset J} {D : J → Set V} {p : V} :
    p ∈ activeSingularSupport active D ↔ (∃ j : active, p ∈ intrinsicFrontier ℝ (D j.1)) ∨
      ∃ j₁ j₂ : active, (affineSpan ℝ (D j₁.1)).direction ≠ (affineSpan ℝ (D j₂.1)).direction ∧
        p ∈ D j₁.1 ∧ p ∈ D j₂.1 := by rw [activeSingularSupport, mem_singularSupport]

/-- Empty active wall index set has empty singular support. -/
@[simp, grind =] theorem activeSingularSupport_empty (D : J → Set V) :
    activeSingularSupport (∅ : Finset J) D = ∅ := by ext p; simp [activeSingularSupport]

/-- Active walls containing a point outside `activeSingularSupport` share the same affine span. -/
theorem affineSpan_eq_of_notMem_activeSingularSupport {active : Finset J} {D : J → Set V}
    {j₁ j₂ : J} (hj₁ : j₁ ∈ active) (hj₂ : j₂ ∈ active) {p : V}
    (hp : p ∉ activeSingularSupport active D) (hp₁ : p ∈ D j₁) (hp₂ : p ∈ D j₂) :
    affineSpan ℝ (D j₁) = affineSpan ℝ (D j₂) :=
  affineSpan_eq_of_notMem_singularSupport (W := fun j : active ↦ D j.1) (i := ⟨j₁, hj₁⟩)
    (j := ⟨j₂, hj₂⟩) hp hp₁ hp₂

/-- Rational-normal walls in `active` have closed active wall support. -/
theorem isClosed_activeWallSupport [AddCommGroup Λ] {i : Λ →+ V} (hi : Toric.IsIntegralLattice i)
    (active : Finset J) {D : J → Set V}
    (hpoly : ∀ j ∈ active, IsRationalNormalPolyhedron hi (D j)) :
    IsClosed (activeWallSupport active D) :=
  isClosed_biUnion_finset fun j hj ↦ (hpoly j hj).isClosed
end Normed
section Tangential
variable [Ring R] [AddCommMonoid Γ] [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : Λ →+ V} {hi : Toric.IsIntegralLattice i} {d : PositiveDegrees Γ} {ρ : Γ →+ Λ}
  {active : Finset J} {D : J → Set V}
/-- Local wall-crossing operator law at cutoff `k`: `Υ p v = LinearMap.id` off `activeWallSupport`,
and off `activeSingularSupport` every monomial in `Υ p v (single g 1) - single g 1` shifts `g` by a
nonzero positive degree `n` (`d.degree n ≤ k`) tangent to all active walls through `p`. -/
def IsTangentialWallOperator (hi : Toric.IsIntegralLattice i) (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)
    (active : Finset J) (D : J → Set V) (k : ℕ)
    (Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)) : Prop :=
  let _ := hi.finiteDimensional; (∀ p ∉ activeWallSupport active D, ∀ v : V, Υ p v = LinearMap.id) ∧
  (∀ p ∈ activeWallSupport active D \ activeSingularSupport active D, ∀ (v : V) (g g' : Γ),
    g' ∈ (Υ p v (.single g 1) - .single g 1).coeff.support → ∃ n ∈ d.monoid, n ≠ 0 ∧
      d.degree n ≤ k ∧ g' = g + n ∧
        ∀ j ∈ active, p ∈ D j → i (ρ n) ∈ (affineSpan ℝ (D j)).direction)

/-- Definitional characterization of `IsTangentialWallOperator`. -/
@[simp, grind =] theorem isTangentialWallOperator_iff {k : ℕ}
    {Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)} :
    IsTangentialWallOperator hi d ρ active D k Υ ↔
      (∀ p ∉ activeWallSupport active D, ∀ v : V, Υ p v = LinearMap.id) ∧
      (∀ p ∈ activeWallSupport active D \ activeSingularSupport active D, ∀ (v : V) (g g' : Γ),
        g' ∈ (Υ p v (.single g 1) - .single g 1).coeff.support → ∃ n ∈ d.monoid, n ≠ 0 ∧
          d.degree n ≤ k ∧ g' = g + n ∧
            ∀ j ∈ active, p ∈ D j → i (ρ n) ∈ (affineSpan ℝ (D j)).direction) := Iff.rfl

/-- The identity operator family satisfies `IsTangentialWallOperator` at every cutoff. -/
theorem isTangentialWallOperator_id (hi : Toric.IsIntegralLattice i) (d : PositiveDegrees Γ)
    (ρ : Γ →+ Λ) (active : Finset J) (D : J → Set V) (k : ℕ) :
    IsTangentialWallOperator hi d ρ active D k (fun _ _ ↦ LinearMap.id (R := R)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ hg' ↦ by simp at hg'⟩

/-- Increasing the degree cutoff preserves `IsTangentialWallOperator`. -/
theorem IsTangentialWallOperator.mono_cutoff {k l : ℕ} (hkl : k ≤ l)
    {Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)}
    (hΥ : IsTangentialWallOperator hi d ρ active D k Υ) :
    IsTangentialWallOperator hi d ρ active D l Υ :=
  ⟨hΥ.1, fun p hp v g g' hg' ↦ let ⟨n, hn, hn0, hdeg, hgn, htan⟩ := hΥ.2 p hp v g g' hg'
    ⟨n, hn, hn0, hdeg.trans (Int.ofNat_le.mpr hkl), hgn, htan⟩⟩
end Tangential
end WallOperators

/-! ### Combinatorial broken lines, trajectories, and scattering broken lines -/

/-- Combinatorial broken line in `V` with coefficients in `R` and exponents in `Γ`. -/
@[ext] structure BrokenLine (R Γ V : Type*) where
  /-- Number of wall-crossing breaks along the broken line. -/
  numBreaks : ℕ
  /-- Wall-crossing break parameters `t_0, ..., t_{numBreaks - 1}` in `ℝ`. -/
  breakTime : Fin numBreaks → ℝ
  /-- Break vertices together with the terminal endpoint at `Fin.last numBreaks`. -/
  vertex : Fin (numBreaks + 1) → V
  /-- Monomial coefficients attached to the `numBreaks + 1` affine domains. -/
  coeff : Fin (numBreaks + 1) → R
  /-- Monomial exponents attached to the `numBreaks + 1` affine domains. -/
  exponent : Fin (numBreaks + 1) → Γ

namespace BrokenLine
section Combinatorial
variable {R Γ V : Type*}
/-- Asymptotic incoming exponent `β.exponent 0` on the initial unbounded ray. -/
def initialExponent (β : BrokenLine R Γ V) : Γ := β.exponent 0

/-- Definitional expansion of `BrokenLine.initialExponent`. -/
theorem initialExponent_def (β : BrokenLine R Γ V) : β.initialExponent = β.exponent 0 := by rfl

/-- Terminal exponent `β.exponent (Fin.last β.numBreaks)` on the final segment ending at `t = 0`. -/
def terminalExponent (β : BrokenLine R Γ V) : Γ := β.exponent (Fin.last β.numBreaks)

/-- Definitional expansion of `BrokenLine.terminalExponent`. -/
theorem terminalExponent_def (β : BrokenLine R Γ V) :
    β.terminalExponent = β.exponent (Fin.last β.numBreaks) := by rfl

/-- Initial monomial coefficient `β.coeff 0` on the asymptotic incoming ray. -/
def initialCoeff (β : BrokenLine R Γ V) : R := β.coeff 0

/-- Definitional expansion of `BrokenLine.initialCoeff`. -/
theorem initialCoeff_def (β : BrokenLine R Γ V) : β.initialCoeff = β.coeff 0 := by rfl

/-- Terminal monomial coefficient `β.coeff (Fin.last β.numBreaks)` at the basepoint. -/
def terminalCoeff (β : BrokenLine R Γ V) : R := β.coeff (Fin.last β.numBreaks)

/-- Definitional expansion of `BrokenLine.terminalCoeff`. -/
theorem terminalCoeff_def (β : BrokenLine R Γ V) :
    β.terminalCoeff = β.coeff (Fin.last β.numBreaks) := by rfl

/-- Terminal basepoint `β.vertex (Fin.last β.numBreaks)` reached at `t = 0`. -/
def endpoint (β : BrokenLine R Γ V) : V := β.vertex (Fin.last β.numBreaks)

/-- Definitional expansion of `BrokenLine.endpoint`. -/
theorem endpoint_def (β : BrokenLine R Γ V) : β.endpoint = β.vertex (Fin.last β.numBreaks) := by rfl

/-- Extended parameter sequence `Fin.snoc β.breakTime 0` appending `0` at the terminal index. -/
def extendedTime (β : BrokenLine R Γ V) : Fin (β.numBreaks + 1) → ℝ := Fin.snoc β.breakTime 0

/-- Definitional expansion of `BrokenLine.extendedTime`. -/
theorem extendedTime_def (β : BrokenLine R Γ V) : β.extendedTime = Fin.snoc β.breakTime 0 := by rfl

/-- At break index `s.castSucc`, `extendedTime` returns `breakTime s`. -/
@[simp, grind =] theorem extendedTime_castSucc (β : BrokenLine R Γ V) (s : Fin β.numBreaks) :
    β.extendedTime s.castSucc = β.breakTime s := by simp [extendedTime]

/-- At the terminal index `Fin.last β.numBreaks`, `extendedTime` equals `0`. -/
@[simp, grind =] theorem extendedTime_last (β : BrokenLine R Γ V) :
    β.extendedTime (Fin.last β.numBreaks) = 0 := by simp [extendedTime]

/-- Break index `s` is a genuine bend if its outgoing and incoming exponents differ. -/
def IsGenuineBend (β : BrokenLine R Γ V) (s : Fin β.numBreaks) : Prop :=
  β.exponent s.succ ≠ β.exponent s.castSucc

/-- Definitional characterization of `BrokenLine.IsGenuineBend`. -/
@[simp, grind =] theorem isGenuineBend_iff (β : BrokenLine R Γ V) (s : Fin β.numBreaks) :
    β.IsGenuineBend s ↔ β.exponent s.succ ≠ β.exponent s.castSucc := Iff.rfl

/-- Number of genuine bends along `β`, defined as the cardinality of `{s | β.IsGenuineBend s}`. -/
noncomputable def genuineBendCount (β : BrokenLine R Γ V) : ℕ := by
  classical exact (Finset.univ.filter fun s : Fin β.numBreaks ↦ β.IsGenuineBend s).card

/-- Definitional expansion of `BrokenLine.genuineBendCount`. -/
theorem genuineBendCount_def [DecidableEq Γ] (β : BrokenLine R Γ V) :
    β.genuineBendCount = (Finset.univ.filter fun s : Fin β.numBreaks ↦
      β.exponent s.succ ≠ β.exponent s.castSucc).card := by
  classical rw [genuineBendCount]; congr 1; ext s
  rw [@Finset.mem_filter _ (fun s ↦ β.IsGenuineBend s),
    @Finset.mem_filter _ (fun s : Fin β.numBreaks ↦ β.exponent s.succ ≠ β.exponent s.castSucc)]
  simp [IsGenuineBend]

/-- The number of genuine bends along `β` is at most `β.numBreaks`. -/
theorem genuineBendCount_le_numBreaks (β : BrokenLine R Γ V) :
    β.genuineBendCount ≤ β.numBreaks := by
  classical rw [genuineBendCount]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- A broken line with zero breaks has zero genuine bends. -/
@[simp, grind =] theorem genuineBendCount_of_numBreaks_eq_zero {β : BrokenLine R Γ V}
    (h : β.numBreaks = 0) : β.genuineBendCount = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ β.genuineBendCount_le_numBreaks)

/-- Equality criterion for broken lines sharing the same `numBreaks`. -/
theorem eq_of_numBreaks_eq {β₁ β₂ : BrokenLine R Γ V} (hn : β₁.numBreaks = β₂.numBreaks)
    (hbt : ∀ s, β₁.breakTime s = β₂.breakTime (s.cast hn))
    (hvx : ∀ s, β₁.vertex s = β₂.vertex (s.cast (congrArg (· + 1) hn)))
    (hcf : ∀ s, β₁.coeff s = β₂.coeff (s.cast (congrArg (· + 1) hn)))
    (hex : ∀ s, β₁.exponent s = β₂.exponent (s.cast (congrArg (· + 1) hn))) : β₁ = β₂ := by
  rcases β₁ with ⟨r₁, _, _, _, _⟩; rcases β₂ with ⟨r₂, _, _, _, _⟩
  change r₁ = r₂ at hn; subst hn; congr <;> exact funext ‹_›

private lemma strictMono_extendedTime {β : BrokenLine R Γ V} (hmono : StrictMono β.breakTime)
    (hneg : ∀ s, β.breakTime s < 0) : StrictMono β.extendedTime := fun a b hab ↦ by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simpa using hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
    simpa using hneg a'
  · exact absurd hab (not_lt_of_ge (Fin.le_last _))

private noncomputable def domainIndex (β : BrokenLine R Γ V) (t : ℝ) : Fin (β.numBreaks + 1) :=
  ⟨(Finset.univ.filter fun s : Fin β.numBreaks ↦ β.breakTime s < t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private lemma domainIndex_eq_zero {β : BrokenLine R Γ V} {t : ℝ}
    (h : ∀ s : Fin β.numBreaks, t ≤ β.breakTime s) : β.domainIndex t = 0 := by
  ext; simpa [domainIndex] using h

private lemma domainIndex_eq_last {β : BrokenLine R Γ V} {t : ℝ}
    (h : ∀ s : Fin β.numBreaks, β.breakTime s < t) : β.domainIndex t = Fin.last β.numBreaks := by
  ext; simp [domainIndex, Finset.filter_true_of_mem (fun s _ ↦ h s)]

private lemma domainIndex_eq_of_strictMono {β : BrokenLine R Γ V} (hmono : StrictMono β.breakTime)
    (k : Fin (β.numBreaks + 1)) {t : ℝ}
    (hlo : ∀ hk : 0 < k.1, β.breakTime ⟨k.1 - 1, by omega⟩ < t) (hhi : t ≤ β.extendedTime k) :
    β.domainIndex t = k := by
  ext; simp only [domainIndex]
  have hfilt : (Finset.univ.filter fun s : Fin β.numBreaks ↦ β.breakTime s < t) =
      Finset.univ.filter (fun s : Fin β.numBreaks ↦ s.1 < k.1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hst ↦ ?_, fun hsk ↦ (hmono.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt
      (hlo (Nat.zero_lt_of_lt hsk))⟩
    by_contra! hle; let k' : Fin β.numBreaks := ⟨k.1, lt_of_le_of_lt hle s.2⟩
    rw [show k = k'.castSucc from Fin.ext rfl, extendedTime_castSucc] at hhi
    linarith [hmono.monotone (show k' ≤ s from Fin.mk_le_mk.mpr hle)]
  rw [hfilt]; rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
  · rw [show (Finset.univ.filter fun s : Fin β.numBreaks ↦ s.1 < k'.castSucc.1) = Finset.Iio k' by
      ext s; simp [Fin.val_fin_lt], Fin.card_Iio, Fin.val_castSucc]
  · rw [Finset.filter_true_of_mem fun s _ ↦ s.2, Finset.card_univ, Fintype.card_fin, Fin.val_last]
end Combinatorial
section TerminalMonomial
variable {R Γ V : Type*} [Semiring R]
/-- Terminal monomial `single β.terminalExponent β.terminalCoeff` contributed by `β` at `t = 0`. -/
noncomputable def terminalMonomial (β : BrokenLine R Γ V) : AddMonoidAlgebra R Γ :=
  .single β.terminalExponent β.terminalCoeff

/-- Definitional expansion of `BrokenLine.terminalMonomial`. -/
theorem terminalMonomial_def (β : BrokenLine R Γ V) :
    β.terminalMonomial = .single β.terminalExponent β.terminalCoeff := by rfl

/-- Coefficient `Finsupp` of `β.terminalMonomial` is `Finsupp.single`. -/
@[simp, grind =] theorem coeff_terminalMonomial (β : BrokenLine R Γ V) :
    β.terminalMonomial.coeff = Finsupp.single β.terminalExponent β.terminalCoeff := by rfl
end TerminalMonomial
section Trajectory
variable {R Γ Λ V : Type*} [AddCommMonoid Γ] [AddCommGroup Λ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V}
/-- Segment continuity equations `p_{s + 1} - p_s = -(t_{s + 1} - t_s) • i (ρ (g_{s + 1}))`. -/
def SatisfiesContinuity (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (β : BrokenLine R Γ V) : Prop := let _ := hi.finiteDimensional
  ∀ s : Fin β.numBreaks, β.vertex s.succ - β.vertex s.castSucc =
    -(β.extendedTime s.succ - β.extendedTime s.castSucc) • i (ρ (β.exponent s.succ))

/-- Definitional characterization of `BrokenLine.SatisfiesContinuity`. -/
@[simp, grind =] theorem satisfiesContinuity_iff {hi : Toric.IsIntegralLattice i}
    {ρ : Γ →+ Λ} {β : BrokenLine R Γ V} : β.SatisfiesContinuity hi ρ ↔ ∀ s : Fin β.numBreaks,
      β.vertex s.succ - β.vertex s.castSucc =
        -(β.extendedTime s.succ - β.extendedTime s.castSucc) • i (ρ (β.exponent s.succ)) := Iff.rfl

/-- Piecewise-affine trajectory `|β| : ℝ → V` with velocity `-i (ρ (β.exponent s))`. -/
noncomputable def trajectory (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (β : BrokenLine R Γ V) (t : ℝ) : V := let _ := hi.finiteDimensional; let s := β.domainIndex t
  β.vertex s - (t - β.extendedTime s) • i (ρ (β.exponent s))

/-- Definitional expansion of `BrokenLine.trajectory`. -/
theorem trajectory_def (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (β : BrokenLine R Γ V)
    (t : ℝ) : β.trajectory hi ρ t = let s : Fin (β.numBreaks + 1) :=
        ⟨(Finset.univ.filter fun s : Fin β.numBreaks ↦ β.breakTime s < t).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
      β.vertex s - (t - β.extendedTime s) • i (ρ (β.exponent s)) := by rfl

/-- When all break times are negative, `|β|(0)` equals the terminal basepoint `β.endpoint`. -/
theorem trajectory_zero (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (β : BrokenLine R Γ V)
    (hneg : ∀ s, β.breakTime s < 0) : β.trajectory hi ρ 0 = β.endpoint := by
  simp [trajectory, endpoint, domainIndex_eq_last hneg]

/-- When break times are strictly increasing, `|β|(t_s)` equals the `s`-th break vertex. -/
theorem trajectory_breakTime (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (β : BrokenLine R Γ V)
    (hmono : StrictMono β.breakTime) (s : Fin β.numBreaks) :
    β.trajectory hi ρ (β.breakTime s) = β.vertex s.castSucc := by
  have hdom : β.domainIndex (β.breakTime s) = s.castSucc := by
    refine domainIndex_eq_of_strictMono hmono s.castSucc (fun hs ↦ ?_) (by simp)
    have hlt : s.1 - 1 < s.1 := by rw [Fin.val_castSucc] at hs; omega
    exact hmono (Fin.mk_lt_mk.mpr hlt)
  simp [trajectory, hdom]

/-- On `(-∞, extendedTime 0]`, `|β|` travels with constant velocity `-i (ρ β.initialExponent)`. -/
theorem trajectory_eq_on_Iic_zero_index (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (β : BrokenLine R Γ V) (hmono : StrictMono β.breakTime) (hneg : ∀ s, β.breakTime s < 0)
    {t : ℝ} (ht : t ≤ β.extendedTime 0) :
    β.trajectory hi ρ t = β.vertex 0 - (t - β.extendedTime 0) • i (ρ β.initialExponent) := by
  have hext := strictMono_extendedTime hmono hneg
  simp [trajectory, initialExponent, domainIndex_eq_zero fun s ↦
    ht.trans (extendedTime_castSucc β s ▸ hext.monotone (Fin.zero_le _))]

/-- On each bounded domain `[t_s, t_{s + 1}]`, segment continuity gives the affine formula. -/
theorem trajectory_eq_on_Icc (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (β : BrokenLine R Γ V)
    (hmono : StrictMono β.breakTime) (hcont : β.SatisfiesContinuity hi ρ) (s : Fin β.numBreaks)
    {t : ℝ} (ht : t ∈ Set.Icc (β.extendedTime s.castSucc) (β.extendedTime s.succ)) :
    β.trajectory hi ρ t =
      β.vertex s.succ - (t - β.extendedTime s.succ) • i (ρ (β.exponent s.succ)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [extendedTime_castSucc, trajectory_breakTime hi ρ β hmono s, sub_eq_iff_eq_add.mp (hcont s),
      show -(β.extendedTime s.succ - β.extendedTime s.castSucc) =
        β.breakTime s - β.extendedTime s.succ by rw [extendedTime_castSucc, neg_sub],
      add_comm, add_sub_cancel_right]
  · simp [trajectory, domainIndex_eq_of_strictMono hmono s.succ
      (fun _ ↦ by rw [extendedTime_castSucc] at hlt; simpa [Fin.val_succ] using hlt) ht.2]

private lemma continuousOn_trajectory_Iic_aux (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (β : BrokenLine R Γ V) (hmono : StrictMono β.breakTime) (hneg : ∀ s, β.breakTime s < 0)
    (hcont : β.SatisfiesContinuity hi ρ) (u : Fin (β.numBreaks + 1)) :
    ContinuousOn (β.trajectory hi ρ) (Set.Iic (β.extendedTime u)) := by
  induction u using Fin.induction with
  | zero => exact ContinuousOn.congr (by fun_prop) fun _ ↦
      trajectory_eq_on_Iic_zero_index hi ρ β hmono hneg
  | succ s ih =>
    have hle := (strictMono_extendedTime hmono hneg s.castSucc_lt_succ).le
    rw [show Set.Iic (β.extendedTime s.succ) = Set.Iic (β.extendedTime s.castSucc) ∪
        Set.Icc (β.extendedTime s.castSucc) (β.extendedTime s.succ) by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun ht ↦ (le_or_gt t (β.extendedTime s.castSucc)).elim Or.inl
        (fun h ↦ Or.inr ⟨h.le, ht⟩), fun ht ↦ ht.elim (fun h ↦ h.trans hle) And.right⟩]
    exact ih.union_of_isClosed
      (ContinuousOn.congr (by fun_prop) fun _ ↦ trajectory_eq_on_Icc hi ρ β hmono hcont s)
      isClosed_Iic isClosed_Icc

/-- Under strict break monotonicity, negative break times, and segment continuity, the
piecewise-affine trajectory `β.trajectory hi ρ` is continuous on `(-∞, 0]`. -/
theorem continuousOn_trajectory (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (β : BrokenLine R Γ V)
    (hmono : StrictMono β.breakTime) (hneg : ∀ s, β.breakTime s < 0)
    (hcont : β.SatisfiesContinuity hi ρ) : ContinuousOn (β.trajectory hi ρ) (Set.Iic 0) := by
  simpa using continuousOn_trajectory_Iic_aux hi ρ β hmono hneg hcont (Fin.last β.numBreaks)
end Trajectory
section Scattering
variable {R Γ Λ V J : Type*} [Semiring R] [AddCommMonoid Γ] [AddCommGroup Λ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V} {hi : Toric.IsIntegralLattice i}
  {ρ : Γ →+ Λ} {active : Finset J} {D : J → Set V} {m : J → (Λ →+ ℤ)}
  {Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)} {β : BrokenLine R Γ V}
/-- Predicate asserting that `β` is a scattering broken line for `(active, D, m, Υ)`. -/
def IsScatteringBrokenLine (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (active : Finset J)
    (D : J → Set V) (m : J → (Λ →+ ℤ))
    (Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)) (β : BrokenLine R Γ V) : Prop :=
  StrictMono β.breakTime ∧ (∀ s : Fin β.numBreaks, β.breakTime s < 0) ∧ β.initialCoeff = 1 ∧
  (∀ s : Fin (β.numBreaks + 1), β.coeff s ≠ 0) ∧
  (∀ s : Fin (β.numBreaks + 1), ρ (β.exponent s) ≠ 0) ∧ β.SatisfiesContinuity hi ρ ∧
  β.endpoint ∉ activeWallSupport active D ∧
  (∀ t ≤ 0, β.trajectory hi ρ t ∉ activeSingularSupport active D) ∧
  (∀ t ≤ 0, β.trajectory hi ρ t ∈ activeWallSupport active D ↔ t ∈ Set.range β.breakTime) ∧
  (∀ (s : Fin β.numBreaks), ∀ j ∈ active, β.vertex s.castSucc ∈ D j →
    hi.realCharacter (m j) (-i (ρ (β.exponent s.castSucc))) ≠ 0) ∧
  (∀ s : Fin β.numBreaks, β.coeff s.succ = (Υ (β.vertex s.castSucc) (-i (ρ (β.exponent s.castSucc)))
    (.single (β.exponent s.castSucc) (β.coeff s.castSucc))).coeff (β.exponent s.succ))

/-- Definitional characterization of `BrokenLine.IsScatteringBrokenLine`. -/
@[simp, grind =] theorem isScatteringBrokenLine_iff : β.IsScatteringBrokenLine hi ρ active D m Υ ↔
    StrictMono β.breakTime ∧ (∀ s : Fin β.numBreaks, β.breakTime s < 0) ∧ β.initialCoeff = 1 ∧
    (∀ s : Fin (β.numBreaks + 1), β.coeff s ≠ 0) ∧
    (∀ s : Fin (β.numBreaks + 1), ρ (β.exponent s) ≠ 0) ∧ β.SatisfiesContinuity hi ρ ∧
    β.endpoint ∉ activeWallSupport active D ∧
    (∀ t ≤ 0, β.trajectory hi ρ t ∉ activeSingularSupport active D) ∧
    (∀ t ≤ 0, β.trajectory hi ρ t ∈ activeWallSupport active D ↔ t ∈ Set.range β.breakTime) ∧
    (∀ (s : Fin β.numBreaks), ∀ j ∈ active, β.vertex s.castSucc ∈ D j →
      hi.realCharacter (m j) (-i (ρ (β.exponent s.castSucc))) ≠ 0) ∧
    (∀ s : Fin β.numBreaks, β.coeff s.succ =
      (Υ (β.vertex s.castSucc) (-i (ρ (β.exponent s.castSucc)))
        (.single (β.exponent s.castSucc) (β.coeff s.castSucc))).coeff (β.exponent s.succ)) :=
  Iff.rfl

/-- Break vertices lie on `activeWallSupport \ activeSingularSupport`. -/
theorem IsScatteringBrokenLine.vertex_castSucc_mem_sdiff
    (h : β.IsScatteringBrokenLine hi ρ active D m Υ) (s : Fin β.numBreaks) :
    β.vertex s.castSucc ∈ activeWallSupport active D \ activeSingularSupport active D := by
  have ht : β.breakTime s ≤ 0 := (h.2.1 s).le; have htr := β.trajectory_breakTime hi ρ h.1 s
  exact ⟨htr ▸ (h.2.2.2.2.2.2.2.2.1 _ ht).mpr ⟨s, rfl⟩, htr ▸ h.2.2.2.2.2.2.2.1 _ ht⟩

/-- The trajectory of any scattering broken line is continuous on `(-∞, 0]`. -/
theorem IsScatteringBrokenLine.continuousOn_trajectory
    (h : β.IsScatteringBrokenLine hi ρ active D m Υ) :
    ContinuousOn (β.trajectory hi ρ) (Set.Iic 0) :=
  BrokenLine.continuousOn_trajectory hi ρ β h.1 h.2.1 h.2.2.2.2.2.1
end Scattering
end BrokenLine

/-! ### Theta sums -/
section ThetaSum
variable {R Γ V : Type*} [Semiring R]
/-- Theta sum over a finite set `B` of broken lines, summing their terminal monomials. -/
noncomputable def thetaSum (B : Finset (BrokenLine R Γ V)) : AddMonoidAlgebra R Γ :=
  ∑ β ∈ B, β.terminalMonomial

/-- Definitional expansion of `thetaSum`. -/
theorem thetaSum_def (B : Finset (BrokenLine R Γ V)) :
    thetaSum B = ∑ β ∈ B, β.terminalMonomial := by rfl

/-- The theta sum over the empty set of broken lines is `0`. -/
@[simp, grind =] theorem thetaSum_empty : thetaSum (∅ : Finset (BrokenLine R Γ V)) = 0 := by
  simp [thetaSum]

/-- The theta sum over a singleton `{β}` is `β.terminalMonomial`. -/
@[simp, grind =] theorem thetaSum_singleton (β : BrokenLine R Γ V) :
    thetaSum ({β} : Finset (BrokenLine R Γ V)) = β.terminalMonomial := by simp [thetaSum]

/-- Inserting a new broken line `β ∉ B` adds `β.terminalMonomial` to `thetaSum B`. -/
theorem thetaSum_insert [DecidableEq (BrokenLine R Γ V)] {β : BrokenLine R Γ V}
    {B : Finset (BrokenLine R Γ V)} (hβ : β ∉ B) :
    thetaSum (insert β B) = β.terminalMonomial + thetaSum B := by exact Finset.sum_insert hβ

/-- Disjoint union of broken-line sets splits `thetaSum` additively. -/
theorem thetaSum_union [DecidableEq (BrokenLine R Γ V)] {B₁ B₂ : Finset (BrokenLine R Γ V)}
    (hdisj : Disjoint B₁ B₂) : thetaSum (B₁ ∪ B₂) = thetaSum B₁ + thetaSum B₂ := by
  exact Finset.sum_union hdisj

/-- Coefficient `Finsupp` of `thetaSum B` is the sum of terminal monomial coefficients. -/
@[simp, grind =] theorem coeff_thetaSum (B : Finset (BrokenLine R Γ V)) :
    (thetaSum B).coeff = ∑ β ∈ B, β.terminalMonomial.coeff := by simp [thetaSum]
end ThetaSum

/-! ### Perpendicular momentum conservation and positive-degree bend bounds -/
namespace BrokenLine
section JumpsAndBounds
variable {R Γ Λ V J : Type*} [Ring R] [AddCommMonoid Γ] [IsCancelAdd Γ] [AddCommGroup Λ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V}
  {hi : Toric.IsIntegralLattice i} {d : PositiveDegrees Γ} {ρ : Γ →+ Λ}
  {active : Finset J} {D : J → Set V} {m : J → (Λ →+ ℤ)} {k : ℕ}
  {Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)}
/-- Unique tangential positive-degree exponent jump at every break of a scattering broken line. -/
theorem existsUnique_exponent_jump_of_isScatteringBrokenLine
    (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ) (s : Fin β.numBreaks) :
    ∃! n : Γ, n ∈ d.monoid ∧ d.degree n ≤ k ∧ β.exponent s.succ = β.exponent s.castSucc + n ∧
      (∀ j ∈ active, β.vertex s.castSucc ∈ D j → i (ρ n) ∈ (affineSpan ℝ (D j)).direction) := by
  by_cases hbend : β.exponent s.succ = β.exponent s.castSucc
  · refine ⟨0, ⟨d.monoid.zero_mem, by simp, by simp [hbend], fun _ _ _ ↦ by simp⟩,
      fun n ⟨_, _, hgn, _⟩ ↦ add_left_cancel (hgn.symm.trans (by simp [hbend]))⟩
  · have hce : β.coeff s.succ = (β.coeff s.castSucc) *
        (Υ (β.vertex s.castSucc) (-i (ρ (β.exponent s.castSucc)))
          (.single (β.exponent s.castSucc) 1)).coeff (β.exponent s.succ) := by
      rw [hβ.2.2.2.2.2.2.2.2.2.2 s, show AddMonoidAlgebra.single (β.exponent s.castSucc)
        (β.coeff s.castSucc) = (β.coeff s.castSucc) • AddMonoidAlgebra.single
          (β.exponent s.castSucc) (1 : R) by simp [AddMonoidAlgebra.smul_single],
        map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨n, hn_mem, _, hn_deg, hgn, htan⟩ := hΥ.2 (β.vertex s.castSucc)
      (hβ.vertex_castSucc_mem_sdiff s) (-i (ρ (β.exponent s.castSucc))) (β.exponent s.castSucc)
      (β.exponent s.succ) (by
        rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hbend, sub_zero]
        exact right_ne_zero_of_mul (hce ▸ hβ.2.2.2.1 s.succ))
    exact ⟨n, ⟨hn_mem, hn_deg, hgn, htan⟩, fun _ ⟨_, _, hgn', _⟩ ↦
      add_left_cancel (hgn'.symm.trans hgn)⟩

/-- Perpendicular momentum conservation across active walls containing `β.vertex s.castSucc`. -/
theorem realCharacter_neg_velocity_succ_eq (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    (hnorm : ∀ j ∈ active, ∀ w ∈ (affineSpan ℝ (D j)).direction, hi.realCharacter (m j) w = 0)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ)
    (s : Fin β.numBreaks) {j : J} (hj : j ∈ active) (hp : β.vertex s.castSucc ∈ D j) :
    hi.realCharacter (m j) (-i (ρ (β.exponent s.succ))) =
      hi.realCharacter (m j) (-i (ρ (β.exponent s.castSucc))) := by
  obtain ⟨n, ⟨_, _, hgn, htan⟩, _⟩ := existsUnique_exponent_jump_of_isScatteringBrokenLine hΥ hβ s
  rw [hgn, map_add, map_add, map_neg, map_add, hnorm j hj _ (htan j hj hp), add_zero, map_neg]

/-- Outgoing velocities remain transverse to every active wall crossed at break `s`. -/
theorem realCharacter_neg_velocity_succ_ne_zero (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    (hnorm : ∀ j ∈ active, ∀ w ∈ (affineSpan ℝ (D j)).direction, hi.realCharacter (m j) w = 0)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ)
    (s : Fin β.numBreaks) {j : J} (hj : j ∈ active) (hp : β.vertex s.castSucc ∈ D j) :
    hi.realCharacter (m j) (-i (ρ (β.exponent s.succ))) ≠ 0 :=
  (realCharacter_neg_velocity_succ_eq hΥ hnorm hβ s hj hp).symm ▸ hβ.2.2.2.2.2.2.2.2.2.1 s j hj hp

/-- Monotonicity of `d.degree` across every break of a scattering broken line. -/
theorem degree_exponent_castSucc_le_succ (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ) (s : Fin β.numBreaks) :
    d.degree (β.exponent s.castSucc) ≤ d.degree (β.exponent s.succ) := by
  obtain ⟨n, ⟨hn_mem, _, hgn, _⟩, _⟩ := existsUnique_exponent_jump_of_isScatteringBrokenLine hΥ hβ s
  have hnn := d.degree_nonneg hn_mem; rw [hgn, map_add]; omega

/-- Strict positive-degree jump at every genuine bend. -/
theorem degree_exponent_castSucc_add_one_le_of_isGenuineBend
    (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ)
    {s : Fin β.numBreaks} (hbend : β.IsGenuineBend s) :
    d.degree (β.exponent s.castSucc) + 1 ≤ d.degree (β.exponent s.succ) := by
  obtain ⟨n, ⟨hn_mem, _, hgn, _⟩, _⟩ := existsUnique_exponent_jump_of_isScatteringBrokenLine hΥ hβ s
  have hn0 : n ≠ 0 := by rintro rfl; exact hbend (by simpa using hgn)
  have hpos := d.degree_pos hn_mem hn0; rw [hgn, map_add]; omega

/-- Terminal-exponent degree lower bound by `d.degree β.initialExponent + β.genuineBendCount`. -/
theorem degree_initialExponent_add_genuineBendCount_le
    (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ) :
    d.degree β.initialExponent + (β.genuineBendCount : ℤ) ≤ d.degree β.terminalExponent := by
  classical
  have hsum : (β.genuineBendCount : ℤ) ≤
      ∑ s : Fin β.numBreaks, (d.degree (β.exponent s.succ) - d.degree (β.exponent s.castSucc)) := by
    rw [show β.genuineBendCount = (Finset.univ.filter fun s ↦ β.IsGenuineBend s).card by
      rw [genuineBendCount], ← Finset.sum_boole]
    refine Finset.sum_le_sum fun s _ ↦ ?_; split_ifs with hs
    · have := degree_exponent_castSucc_add_one_le_of_isGenuineBend hΥ hβ hs; omega
    · have := degree_exponent_castSucc_le_succ hΥ hβ s; omega
  have h1 := Fin.sum_univ_succ fun u ↦ d.degree (β.exponent u)
  have h2 := Fin.sum_univ_castSucc fun u ↦ d.degree (β.exponent u)
  rw [Finset.sum_sub_distrib] at hsum; rw [initialExponent_def, terminalExponent_def]; linarith

/-- Genuine-bend count upper bound when `d.degree β.terminalExponent ≤ K`. -/
theorem genuineBendCount_le_sub_degree_initialExponent
    (hΥ : IsTangentialWallOperator hi d ρ active D k Υ)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ active D m Υ)
    {K : ℤ} (hK : d.degree β.terminalExponent ≤ K) :
    (β.genuineBendCount : ℤ) ≤ K - d.degree β.initialExponent := by
  have h := degree_initialExponent_add_genuineBendCount_le hΥ hβ; omega
end JumpsAndBounds

/-! ### Straight-line classification for empty diagrams -/
section Straight
variable {R Γ Λ V J : Type*}
/-- Unbent `0`-break broken line ending at `Q` with constant monomial `1 · z^{m₀}`. -/
def straight [One R] (Q : V) (m₀ : Γ) : BrokenLine R Γ V :=
  ⟨0, Fin.elim0, fun _ ↦ Q, fun _ ↦ 1, fun _ ↦ m₀⟩

/-- Definitional expansion of `BrokenLine.straight`. -/
theorem straight_def [One R] (Q : V) (m₀ : Γ) :
    BrokenLine.straight (R := R) Q m₀ = ⟨0, Fin.elim0, fun _ ↦ Q, fun _ ↦ 1, fun _ ↦ m₀⟩ := by rfl

/-- A straight broken line has `0` breaks. -/
@[simp, grind =] theorem straight_numBreaks [One R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).numBreaks = 0 := by rfl

/-- Initial exponent of `BrokenLine.straight Q m₀` is `m₀`. -/
@[simp, grind =] theorem straight_initialExponent [One R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).initialExponent = m₀ := by rfl

/-- Terminal exponent of `BrokenLine.straight Q m₀` is `m₀`. -/
@[simp, grind =] theorem straight_terminalExponent [One R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).terminalExponent = m₀ := by rfl

/-- Initial coefficient of `BrokenLine.straight Q m₀` is `1`. -/
@[simp, grind =] theorem straight_initialCoeff [One R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).initialCoeff = 1 := by rfl

/-- Terminal coefficient of `BrokenLine.straight Q m₀` is `1`. -/
@[simp, grind =] theorem straight_terminalCoeff [One R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).terminalCoeff = 1 := by rfl

/-- Terminal endpoint of `BrokenLine.straight Q m₀` is `Q`. -/
@[simp, grind =] theorem straight_endpoint [One R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).endpoint = Q := by rfl

/-- Terminal monomial of `BrokenLine.straight Q m₀` is `single m₀ 1`. -/
@[simp, grind =] theorem straight_terminalMonomial [Semiring R] (Q : V) (m₀ : Γ) :
    (BrokenLine.straight (R := R) Q m₀).terminalMonomial = .single m₀ 1 := by rfl

/-- Trajectory of `BrokenLine.straight Q m₀` is the affine ray `t ↦ Q - t • i (ρ m₀)`. -/
@[simp, grind =] theorem straight_trajectory [One R] [AddCommMonoid Γ] [AddCommGroup Λ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V} (hi : Toric.IsIntegralLattice i)
    (ρ : Γ →+ Λ) (Q : V) (m₀ : Γ) (t : ℝ) :
    (BrokenLine.straight (R := R) Q m₀).trajectory hi ρ t = Q - t • i (ρ m₀) := by
  let β₀ := BrokenLine.straight (R := R) Q m₀
  change β₀.vertex (β₀.domainIndex t) - (t - β₀.extendedTime (β₀.domainIndex t)) •
    i (ρ (β₀.exponent (β₀.domainIndex t))) = _
  rw [domainIndex_eq_last fun s ↦ Fin.elim0 s, extendedTime_last, sub_zero]; rfl

/-- A `0`-break broken line with initial coefficient `1`, initial exponent `m₀`, and endpoint `Q`
equals `BrokenLine.straight Q m₀`. -/
theorem eq_straight_of_numBreaks_eq_zero [One R] {β : BrokenLine R Γ V} {Q : V} {m₀ : Γ}
    (hr : β.numBreaks = 0) (hc : β.initialCoeff = 1) (hg : β.initialExponent = m₀)
    (hQ : β.endpoint = Q) : β = BrokenLine.straight Q m₀ := by
  exact eq_of_numBreaks_eq hr (fun s ↦ Fin.elim0 (s.cast hr))
    (fun s ↦ by rw [show s = Fin.last β.numBreaks by ext; omega, ← endpoint_def, hQ]; rfl)
    (fun s ↦ by rw [show s = 0 by ext; omega, ← initialCoeff_def, hc]; rfl)
    (fun s ↦ by rw [show s = 0 by ext; omega, ← initialExponent_def, hg]; rfl)

/-- Over `[Nontrivial R]` with `ρ m₀ ≠ 0`, when `active = ∅`, `BrokenLine.straight Q m₀` is the
unique scattering broken line with initial exponent `m₀` and endpoint `Q`. -/
theorem isScatteringBrokenLine_empty_iff_eq_straight [Semiring R] [Nontrivial R]
    [AddCommMonoid Γ] [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V}
    (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) {active : Finset J} (hactive : active = ∅)
    (D : J → Set V) (m : J → (Λ →+ ℤ))
    (Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)) {Q : V} {m₀ : Γ}
    (hm₀ : ρ m₀ ≠ 0) {β : BrokenLine R Γ V} : (β.IsScatteringBrokenLine hi ρ active D m Υ ∧
      β.initialExponent = m₀ ∧ β.endpoint = Q) ↔ β = BrokenLine.straight Q m₀ := by
  subst hactive; refine ⟨fun ⟨hβ, hg₀, hQ⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine eq_straight_of_numBreaks_eq_zero (by_contra fun hne ↦ ?_) hβ.2.2.1 hg₀ hQ
    let s₀ : Fin β.numBreaks := ⟨0, Nat.pos_of_ne_zero hne⟩
    exact absurd ((hβ.2.2.2.2.2.2.2.2.1 _ (hβ.2.1 s₀).le).mpr ⟨s₀, rfl⟩) (by simp)
  · subst h; exact ⟨⟨fun a ↦ Fin.elim0 a, fun s ↦ Fin.elim0 s, rfl, fun _ ↦ one_ne_zero,
      fun _ ↦ hm₀, fun s ↦ Fin.elim0 s, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp [straight],
      fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩, rfl, rfl⟩
end Straight
end BrokenLine

/-- Theta sum of the singleton `{BrokenLine.straight Q m₀}` equals `single m₀ 1`. -/
@[grind =] theorem thetaSum_singleton_straight {R Γ V : Type*} [Semiring R] (Q : V) (m₀ : Γ) :
    thetaSum ({BrokenLine.straight (R := R) Q m₀} : Finset (BrokenLine R Γ V)) = .single m₀ 1 := by
  simp

/-! ### Exact single-wall chamber classification and transport of theta functions -/
section SingleWallDefs
variable {R Γ Λ V J : Type*} [Ring R] [AddCommMonoid Γ] [AddCommGroup Λ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V}
private lemma hyperplane_affineSpan_and_direction (hi : Toric.IsIntegralLattice i) {m : Λ →+ ℤ}
    (hm : m ≠ 0) (c : ℝ) : (affineSpan ℝ {p : V | hi.realCharacter m p = c} : Set V) =
      {p : V | hi.realCharacter m p = c} ∧
    (affineSpan ℝ {p : V | hi.realCharacter m p = c}).direction =
      LinearMap.ker (hi.realCharacter m) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, hi.realCharacter m v₀ ≠ 0 := by
    by_contra! hall; exact hm (hi.realCharacter_injective (LinearMap.ext fun v ↦ by simp [hall v]))
  let p₀ : V := (c / hi.realCharacter m v₀) • v₀
  have hp₀ : hi.realCharacter m p₀ = c := by simp [p₀, div_mul_cancel₀ _ hv₀]
  let H := AffineSubspace.mk' p₀ (LinearMap.ker (hi.realCharacter m))
  have hH : (H : Set V) = {p : V | hi.realCharacter m p = c} := by
    ext p; simp [H, vsub_eq_sub, sub_eq_zero, hp₀]
  rw [← hH, H.affineSpan_coe]; exact ⟨rfl, AffineSubspace.direction_mk' ..⟩

private lemma activeSingularSupport_singleton_hyperplane (hi : Toric.IsIntegralLattice i) (j₀ : J)
    {D : J → Set V} {m : Λ →+ ℤ} (hm : m ≠ 0) {c : ℝ}
    (hD₀ : D j₀ = {p : V | hi.realCharacter m p = c}) :
    activeSingularSupport ({j₀} : Finset J) D = ∅ := by
  obtain ⟨hspan_coe, _⟩ := hyperplane_affineSpan_and_direction hi hm c
  ext x; rw [mem_activeSingularSupport]; simp only [mem_empty_iff_false, iff_false]
  rintro (⟨⟨j, hj⟩, hfront⟩ | ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hne, _⟩)
  · rw [Finset.mem_singleton] at hj; subst hj; rw [hD₀] at hfront
    have hpre : ((↑) ⁻¹' {p : V | hi.realCharacter m p = c} :
        Set (affineSpan ℝ {p : V | hi.realCharacter m p = c})) = Set.univ := by
      ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hy : (y : V) ∈ (affineSpan ℝ {p : V | hi.realCharacter m p = c} : Set V) := y.2
      rwa [hspan_coe] at hy
    rw [intrinsicFrontier, hpre, frontier_univ] at hfront; simp at hfront
  · rw [Finset.mem_singleton] at hj₁ hj₂; subst hj₁; subst hj₂; exact hne rfl

/-- Single-hyperplane criterion for `IsTangentialWallOperator`. -/
theorem isTangentialWallOperator_singleHyperplane (hi : Toric.IsIntegralLattice i)
    (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (j₀ : J) {D : J → Set V} {m : Λ →+ ℤ} (hm : m ≠ 0)
    {c : ℝ} (hD₀ : D j₀ = {p : V | hi.realCharacter m p = c}) {k : ℕ}
    (Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ))
    (hΥ_off : ∀ p ∉ D j₀, ∀ v : V, Υ p v = LinearMap.id) (hΥ_on : ∀ p ∈ D j₀, ∀ (v : V) (g g' : Γ),
      g' ∈ (Υ p v (.single g 1) - .single g 1).coeff.support →
        ∃ n ∈ d.monoid, n ≠ 0 ∧ d.degree n ≤ k ∧ g' = g + n ∧ hi.realCharacter m (i (ρ n)) = 0) :
    IsTangentialWallOperator hi d ρ ({j₀} : Finset J) D k Υ := by
  obtain ⟨_, hdir⟩ := hyperplane_affineSpan_and_direction hi hm c
  refine ⟨fun p hp v ↦ hΥ_off p (by simpa using hp) v, fun p hp v g g' hg' ↦ ?_⟩
  obtain ⟨n, hn_mem, hn0, hdeg, hgn, hker⟩ := hΥ_on p (by simpa using hp.1) v g g' hg'
  refine ⟨n, hn_mem, hn0, hdeg, hgn, fun j hj _ ↦ ?_⟩
  rw [Finset.mem_singleton] at hj; subst hj; rwa [hD₀, hdir, LinearMap.mem_ker]

/-- Crossing time `t_* = (m_ℝ(Q_-) - c) / m_ℝ(i(ρ(m₀)))` of the incoming ray across `{m_ℝ = c}`. -/
noncomputable def singleWallBreakTime (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (m : Λ →+ ℤ) (c : ℝ) (Q : V) (m₀ : Γ) : ℝ :=
  (hi.realCharacter m Q - c) / hi.realCharacter m (i (ρ m₀))

/-- Definitional expansion of `singleWallBreakTime`. -/
theorem singleWallBreakTime_def (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (m : Λ →+ ℤ) (c : ℝ) (Q : V) (m₀ : Γ) : singleWallBreakTime hi ρ m c Q m₀ =
      (hi.realCharacter m Q - c) / hi.realCharacter m (i (ρ m₀)) := by rfl

/-- When `m_ℝ(Q_-) < c` and `m_ℝ(-i(ρ(m₀))) < 0`, `singleWallBreakTime` is strictly negative. -/
theorem singleWallBreakTime_neg {hi : Toric.IsIntegralLattice i} {ρ : Γ →+ Λ} {m : Λ →+ ℤ}
    {c : ℝ} {Q : V} {m₀ : Γ} (hQ : hi.realCharacter m Q < c)
    (hvel : hi.realCharacter m (-i (ρ m₀)) < 0) : singleWallBreakTime hi ρ m c Q m₀ < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hQ) (by rw [map_neg] at hvel; linarith)

/-- Single-break broken line ending at `Q` arriving with `m₀` and exiting `{m_ℝ = c}` with `g₁`. -/
noncomputable def BrokenLine.singleWallCross (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (m : Λ →+ ℤ) (c : ℝ) (Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)
    (Q : V) (m₀ g₁ : Γ) : BrokenLine R Γ V := ⟨1, fun _ ↦ singleWallBreakTime hi ρ m c Q m₀,
  fun s ↦ if s.1 = 0 then Q - singleWallBreakTime hi ρ m c Q m₀ • i (ρ g₁) else Q,
  fun s ↦ if s.1 = 0 then 1 else (Υpos (.single m₀ 1)).coeff g₁,
  fun s ↦ if s.1 = 0 then m₀ else g₁⟩

section SingleWallCrossAPI
variable (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ) (m : Λ →+ ℤ) (c : ℝ)
  (Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ) (Q : V) (m₀ g₁ : Γ)
/-- `BrokenLine.singleWallCross` has exactly `1` break. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_numBreaks :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).numBreaks = 1 := by rfl

/-- Unique break time of `BrokenLine.singleWallCross` is `singleWallBreakTime`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_breakTime
    (s : Fin (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).numBreaks) :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).breakTime s =
      singleWallBreakTime hi ρ m c Q m₀ := by rfl

/-- Initial exponent of `BrokenLine.singleWallCross` is `m₀`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_initialExponent :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).initialExponent = m₀ := by rfl

/-- Terminal exponent of `BrokenLine.singleWallCross` is `g₁`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_terminalExponent :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).terminalExponent = g₁ := by rfl

/-- Initial coefficient of `BrokenLine.singleWallCross` is `1`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_initialCoeff :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).initialCoeff = 1 := by rfl

/-- Terminal coefficient of `BrokenLine.singleWallCross` is `(Υpos (.single m₀ 1)).coeff g₁`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_terminalCoeff :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).terminalCoeff =
      (Υpos (.single m₀ 1)).coeff g₁ := by rfl

/-- Endpoint of `BrokenLine.singleWallCross` is `Q`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_endpoint :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).endpoint = Q := by rfl

/-- Terminal monomial of `BrokenLine.singleWallCross` is the `g₁`-term of `Υpos (single m₀ 1)`. -/
@[simp, grind =] theorem BrokenLine.singleWallCross_terminalMonomial :
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁).terminalMonomial =
      .single g₁ ((Υpos (.single m₀ 1)).coeff g₁) := by simp [BrokenLine.terminalMonomial]

/-- `BrokenLine.singleWallCross` is injective in the outgoing exponent `g₁`. -/
theorem BrokenLine.singleWallCross_injective :
    Function.Injective (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀) :=
  fun _ _ h ↦ by simpa using congrArg BrokenLine.terminalExponent h
end SingleWallCrossAPI
/-- Finite set of `1`-break broken lines ending at `Q` indexed by `Υpos (single m₀ 1)` support. -/
noncomputable def singleWallBrokenLines (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (m : Λ →+ ℤ) (c : ℝ) (Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)
    (Q : V) (m₀ : Γ) : Finset (BrokenLine R Γ V) := by
  classical
  exact (Υpos (AddMonoidAlgebra.single m₀ (1 : R))).coeff.support.image
    (BrokenLine.singleWallCross hi ρ m c Υpos Q m₀)

/-- Membership in `singleWallBrokenLines` is witnessed by an outgoing exponent in `Υpos` support. -/
theorem mem_singleWallBrokenLines {hi : Toric.IsIntegralLattice i} {ρ : Γ →+ Λ} {m : Λ →+ ℤ}
    {c : ℝ} {Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ} {Q : V} {m₀ : Γ}
    {β : BrokenLine R Γ V} : β ∈ singleWallBrokenLines hi ρ m c Υpos Q m₀ ↔
      ∃ g₁ ∈ (Υpos (.single m₀ 1)).coeff.support,
        BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ g₁ = β := by
  classical rw [singleWallBrokenLines, Finset.mem_image]

/-- Exact single-wall theta transport: summing terminal monomials yields `Υpos (single m₀ 1)`. -/
theorem thetaSum_singleWallBrokenLines_eq (hi : Toric.IsIntegralLattice i) (ρ : Γ →+ Λ)
    (m : Λ →+ ℤ) (c : ℝ) (Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ) (Q : V)
    (m₀ : Γ) : thetaSum (singleWallBrokenLines hi ρ m c Υpos Q m₀) = Υpos (.single m₀ 1) := by
  classical
  rw [thetaSum_def, singleWallBrokenLines,
    Finset.sum_image (fun _ _ _ _ h ↦ BrokenLine.singleWallCross_injective hi ρ m c Υpos Q m₀ h)]
  ext g; rw [AddMonoidAlgebra.coeff_sum]
  simp only [BrokenLine.singleWallCross_terminalMonomial, AddMonoidAlgebra.coeff_single]
  set f := (Υpos (AddMonoidAlgebra.single m₀ (1 : R))).coeff
  rw [show (∑ x ∈ f.support, Finsupp.single x (f x)) = f from f.sum_single]

/-- Wall-crossing transport of theta sums across a single hyperplane wall. -/
theorem thetaSum_singleWallBrokenLines_eq_map_straight (hi : Toric.IsIntegralLattice i)
    (ρ : Γ →+ Λ) (m : Λ →+ ℤ) (c : ℝ) (Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)
    (Qneg Qpos : V) (m₀ : Γ) : thetaSum (singleWallBrokenLines hi ρ m c Υpos Qneg m₀) =
      Υpos (thetaSum ({BrokenLine.straight (R := R) Qpos m₀} : Finset (BrokenLine R Γ V))) := by
  rw [thetaSum_singleton_straight, thetaSum_singleWallBrokenLines_eq]

private lemma fin_two_branch {α : Type*} {n : ℕ} (hn : n = 1) (f : Fin (n + 1) → α) (a₀ a₁ : α)
    (h0 : f 0 = a₀) (hlast : f (Fin.last n) = a₁) (s : Fin (n + 1)) :
    f s = if s.1 = 0 then a₀ else a₁ := by
  by_cases hs0 : s.1 = 0; · rw [show s = 0 from Fin.ext hs0, h0]; rfl
  rw [show s = Fin.last n by ext; simp; omega, hlast,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hn])]

private lemma eq_singleWallCross_of_numBreaks_eq_one {hi : Toric.IsIntegralLattice i}
    {ρ : Γ →+ Λ} {m : Λ →+ ℤ} {c : ℝ} {Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ}
    {Q : V} {m₀ : Γ} {β : BrokenLine R Γ V} (hr : β.numBreaks = 1)
    (hbt : β.breakTime ⟨0, by omega⟩ = singleWallBreakTime hi ρ m c Q m₀)
    (hv0 : β.vertex 0 = Q - singleWallBreakTime hi ρ m c Q m₀ • i (ρ β.terminalExponent))
    (hQ : β.endpoint = Q) (hc0 : β.initialCoeff = 1)
    (hc1 : β.terminalCoeff = (Υpos (.single m₀ 1)).coeff β.terminalExponent)
    (hg0 : β.initialExponent = m₀) :
    BrokenLine.singleWallCross hi ρ m c Υpos Q m₀ β.terminalExponent = β :=
  (BrokenLine.eq_of_numBreaks_eq hr (fun s ↦ by rw [show s = ⟨0, by omega⟩ by ext; omega, hbt]; rfl)
    (fin_two_branch hr β.vertex _ _ hv0 hQ) (fin_two_branch hr β.coeff _ _ hc0 hc1)
    (fin_two_branch hr β.exponent _ _ hg0 rfl)).symm

private lemma isScatteringBrokenLine_singleWallCross {hi : Toric.IsIntegralLattice i}
    {d : PositiveDegrees Γ} {ρ : Γ →+ Λ} {j₀ : J} {D : J → Set V} {m : J → (Λ →+ ℤ)}
    (hm : m j₀ ≠ 0) {c : ℝ} (hD₀ : D j₀ = {p : V | hi.realCharacter (m j₀) p = c}) {k : ℕ}
    {Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)}
    (hΥ : IsTangentialWallOperator hi d ρ ({j₀} : Finset J) D k Υ)
    {Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ}
    (hΥ_pos : ∀ p ∈ D j₀, ∀ v : V, hi.realCharacter (m j₀) v < 0 → Υ p v = Υpos)
    {m₀ : Γ} (hvel : hi.realCharacter (m j₀) (-i (ρ m₀)) < 0)
    {Q : V} (hQ : hi.realCharacter (m j₀) Q < c)
    {g₁ : Γ} (hg₁_supp : g₁ ∈ (Υpos (.single m₀ 1)).coeff.support) (hg₁_dir : ρ g₁ ≠ 0) :
    (BrokenLine.singleWallCross hi ρ (m j₀) c Υpos Q m₀ g₁).IsScatteringBrokenLine
      hi ρ ({j₀} : Finset J) D m Υ := by
  have hm₀_ne : ρ m₀ ≠ 0 := fun h0 ↦ by simp [h0] at hvel
  have hden_pos : 0 < hi.realCharacter (m j₀) (i (ρ m₀)) := by rw [map_neg] at hvel; linarith
  have hsing := activeSingularSupport_singleton_hyperplane hi j₀ hm hD₀
  obtain ⟨_, hdir⟩ := hyperplane_affineSpan_and_direction hi hm c
  set tStar := singleWallBreakTime hi ρ (m j₀) c Q m₀
  have htStar_neg := singleWallBreakTime_neg hQ hvel
  have htStar_mul : tStar * hi.realCharacter (m j₀) (i (ρ m₀)) = hi.realCharacter (m j₀) Q - c :=
    div_mul_cancel₀ _ hden_pos.ne'
  have hc₁_ne := Finsupp.mem_support_iff.mp hg₁_supp
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∈ D j₀ := by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, hi.realCharacter (m j₀) v₀ ≠ 0 := by
      by_contra! h; exact hm (hi.realCharacter_injective (LinearMap.ext fun v ↦ by simp [h v]))
    exact ⟨(c / hi.realCharacter (m j₀) v₀) • v₀, by rw [hD₀]; simp [div_mul_cancel₀ _ hv₀]⟩
  have hg₁_char : hi.realCharacter (m j₀) (i (ρ g₁)) = hi.realCharacter (m j₀) (i (ρ m₀)) := by
    by_cases hgm : g₁ = m₀; · rw [hgm]
    obtain ⟨n, _, _, _, hgn, htan⟩ := hΥ.2 w₀
      (by rw [activeWallSupport_singleton, hsing]; exact ⟨hw₀, Set.notMem_empty _⟩)
      (-i (ρ m₀)) m₀ g₁ (by
        rw [hΥ_pos w₀ hw₀ (-i (ρ m₀)) hvel, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub,
          Finsupp.coe_sub, Pi.sub_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hgm, sub_zero]; exact hc₁_ne)
    have hmem_dir := htan j₀ (Finset.mem_singleton_self j₀) hw₀
    rw [hD₀, hdir, LinearMap.mem_ker] at hmem_dir
    rw [hgn, map_add, map_add, map_add, hmem_dir, add_zero]
  set p₁ : V := Q - tStar • i (ρ g₁); have hp₁_char : hi.realCharacter (m j₀) p₁ = c := by
    simp only [p₁, map_sub, map_smul, smul_eq_mul, hg₁_char, htStar_mul]; ring
  let β₁ := BrokenLine.singleWallCross hi ρ (m j₀) c Υpos Q m₀ g₁
  have hmono : StrictMono β₁.breakTime := fun a b hab ↦ by
    have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2
    exact absurd (Fin.ext (by omega : a.1 = b.1)) hab.ne
  have hneg : ∀ s : Fin β₁.numBreaks, β₁.breakTime s < 0 := fun _ ↦ htStar_neg
  have h1_ne_0 : (1 : R) ≠ 0 := fun h10 ↦
    hc₁_ne (by simp [show AddMonoidAlgebra.single m₀ (1 : R) = 0 by simp [h10]])
  have hcont : β₁.SatisfiesContinuity hi ρ := fun s ↦ by
    have hs : s = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s.2); subst hs
    change Q - p₁ = -(β₁.extendedTime (Fin.last β₁.numBreaks) -
      β₁.extendedTime (⟨0, Nat.zero_lt_one⟩ : Fin β₁.numBreaks).castSucc) • i (ρ g₁)
    rw [BrokenLine.extendedTime_last, BrokenLine.extendedTime_castSucc,
      show -(0 - β₁.breakTime ⟨0, Nat.zero_lt_one⟩) = tStar by change -(0 - tStar) = tStar; ring]
    exact sub_sub_cancel Q (tStar • i (ρ g₁))
  refine ⟨hmono, hneg, rfl, ?_, ?_, hcont, ?_,
    fun _ _ ↦ by rw [hsing]; exact Set.notMem_empty _, ?_, ?_, ?_⟩
  · intro s; change (if s.1 = 0 then (1 : R) else _) ≠ 0; split_ifs <;> assumption
  · intro s; change ρ (if s.1 = 0 then m₀ else g₁) ≠ 0; split_ifs <;> assumption
  · rw [activeWallSupport_singleton, hD₀, Set.mem_ofPred_eq]; exact hQ.ne
  · intro t ht; rw [activeWallSupport_singleton, hD₀, Set.mem_ofPred_eq]
    have hext0 : β₁.extendedTime 0 = tStar :=
      BrokenLine.extendedTime_castSucc β₁ ⟨0, Nat.zero_lt_one⟩
    have htraj_char : hi.realCharacter (m j₀) (β₁.trajectory hi ρ t) =
        c - (t - tStar) * hi.realCharacter (m j₀) (i (ρ m₀)) := by
      rcases le_or_gt t tStar with hle | hgt
      · rw [β₁.trajectory_eq_on_Iic_zero_index hi ρ hmono hneg (hext0.symm ▸ hle), hext0,
          show β₁.vertex 0 = p₁ from rfl, show β₁.initialExponent = m₀ from rfl,
          map_sub, hp₁_char, map_smul, smul_eq_mul]
      · let u₀ : Fin β₁.numBreaks := ⟨0, Nat.zero_lt_one⟩
        rw [β₁.trajectory_eq_on_Icc hi ρ hmono hcont u₀ (by
            rw [BrokenLine.extendedTime_castSucc]; exact ⟨hgt.le, ht⟩),
          show β₁.extendedTime u₀.succ = 0 from BrokenLine.extendedTime_last β₁, sub_zero,
          show β₁.vertex u₀.succ = Q from rfl, show β₁.exponent u₀.succ = g₁ from rfl,
          map_sub, map_smul, smul_eq_mul, hg₁_char]; linarith
    rw [htraj_char, show Set.range β₁.breakTime = {tStar} by
      ext u; exact ⟨fun ⟨_, hu⟩ ↦ hu.symm, fun hu ↦ ⟨⟨0, Nat.zero_lt_one⟩, hu.symm⟩⟩,
      Set.mem_singleton_iff]; refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]; ring⟩
    rcases mul_eq_zero.mp (by linarith : (t - tStar) * hi.realCharacter (m j₀) (i (ρ m₀)) = 0)
      with hts | hden0; · linarith
    exact absurd hden0 hden_pos.ne'
  · intro s j hj _; rw [Finset.mem_singleton.mp hj, show s = ⟨0, Nat.zero_lt_one⟩ from
      Fin.ext (Nat.lt_one_iff.mp s.2)]; exact hvel.ne
  · intro s; rw [show s = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (Nat.lt_one_iff.mp s.2)]
    change (Υpos (.single m₀ 1)).coeff g₁ = (Υ p₁ (-i (ρ m₀)) (.single m₀ 1)).coeff g₁
    rw [hΥ_pos p₁ (by rw [hD₀]; exact hp₁_char) (-i (ρ m₀)) hvel]
end SingleWallDefs
section SingleWallClassification
variable {R Γ Λ V J : Type*} [Ring R] [AddCommMonoid Γ] [IsCancelAdd Γ] [AddCommGroup Λ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V}
  {hi : Toric.IsIntegralLattice i} {d : PositiveDegrees Γ} {ρ : Γ →+ Λ}
  {j₀ : J} {D : J → Set V} {m : J → (Λ →+ ℤ)} {c : ℝ} {k : ℕ}
  {Υ : V → V → (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ)}
private lemma realCharacter_trajectory_singleWall (hm : m j₀ ≠ 0)
    (hD₀ : D j₀ = {p : V | hi.realCharacter (m j₀) p = c})
    (hΥ : IsTangentialWallOperator hi d ρ ({j₀} : Finset J) D k Υ)
    {β : BrokenLine R Γ V} (hβ : β.IsScatteringBrokenLine hi ρ ({j₀} : Finset J) D m Υ) :
    ∀ t ≤ 0, hi.realCharacter (m j₀) (β.trajectory hi ρ t) = hi.realCharacter (m j₀) β.endpoint +
      t * hi.realCharacter (m j₀) (-i (ρ β.initialExponent)) := by
  obtain ⟨_, hdir⟩ := hyperplane_affineSpan_and_direction hi hm c
  have hnorm : ∀ j ∈ ({j₀} : Finset J),
      ∀ w ∈ (affineSpan ℝ (D j)).direction, hi.realCharacter (m j) w = 0 := by
    intro j hj w hw; rw [Finset.mem_singleton] at hj; subst hj
    rwa [hD₀, hdir, LinearMap.mem_ker] at hw
  have hvel_const : ∀ u : Fin (β.numBreaks + 1),
      hi.realCharacter (m j₀) (i (ρ (β.exponent u))) =
        hi.realCharacter (m j₀) (i (ρ β.initialExponent)) := Fin.induction rfl fun s ih ↦ by
    have heq := BrokenLine.realCharacter_neg_velocity_succ_eq hΥ hnorm hβ s
      (Finset.mem_singleton_self j₀) (by simpa using (hβ.vertex_castSucc_mem_sdiff s).1)
    rw [map_neg, map_neg, neg_inj] at heq; exact heq.trans ih
  have hvert : ∀ u : Fin (β.numBreaks + 1),
      hi.realCharacter (m j₀) (β.vertex u) = hi.realCharacter (m j₀) β.endpoint -
        β.extendedTime u * hi.realCharacter (m j₀) (i (ρ β.initialExponent)) :=
    Fin.reverseInduction (by simp [BrokenLine.endpoint_def]) fun s ih ↦ by
      have hstep := congrArg (hi.realCharacter (m j₀)) (hβ.2.2.2.2.2.1 s)
      rw [map_sub, neg_smul, map_neg, map_smul, smul_eq_mul, hvel_const s.succ] at hstep; linarith
  intro t _; rw [BrokenLine.trajectory]; set u := β.domainIndex t
  rw [map_sub, map_smul, smul_eq_mul, hvert u, hvel_const u, map_neg]; ring

/-- Positive-chamber single-wall classification over `[Nontrivial R]`: when `c < m_ℝ(Q_+)` and
`m_ℝ(-i(ρ(m₀))) < 0`, `BrokenLine.straight Q m₀` is the unique scattering broken line at `Q_+`. -/
theorem BrokenLine.setOf_isScatteringBrokenLine_singleWall_pos [Nontrivial R]
    (hm : m j₀ ≠ 0) (hD₀ : D j₀ = {p : V | hi.realCharacter (m j₀) p = c})
    (hΥ : IsTangentialWallOperator hi d ρ ({j₀} : Finset J) D k Υ)
    {m₀ : Γ} (hvel : hi.realCharacter (m j₀) (-i (ρ m₀)) < 0)
    {Q : V} (hQ : c < hi.realCharacter (m j₀) Q) :
    {β : BrokenLine R Γ V | β.IsScatteringBrokenLine hi ρ ({j₀} : Finset J) D m Υ ∧
        β.initialExponent = m₀ ∧ β.endpoint = Q} = {BrokenLine.straight Q m₀} := by
  have hm₀_ne : ρ m₀ ≠ 0 := fun h0 ↦ by simp [h0] at hvel
  have hsing := activeSingularSupport_singleton_hyperplane hi j₀ hm hD₀
  ext β; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨hβ, hg₀, hQeq⟩
    refine BrokenLine.eq_straight_of_numBreaks_eq_zero (by_contra fun hne ↦ ?_) hβ.2.2.1 hg₀ hQeq
    let s₀ : Fin β.numBreaks := ⟨0, Nat.pos_of_ne_zero hne⟩
    have ht_neg : β.breakTime s₀ < 0 := hβ.2.1 s₀
    have hmem := (hβ.2.2.2.2.2.2.2.2.1 _ ht_neg.le).mpr ⟨s₀, rfl⟩
    rw [activeWallSupport_singleton, hD₀, Set.mem_ofPred_eq,
      realCharacter_trajectory_singleWall hm hD₀ hΥ hβ (β.breakTime s₀) ht_neg.le,
      hg₀, hQeq] at hmem; nlinarith
  · rintro rfl
    refine ⟨⟨fun a ↦ Fin.elim0 a, fun s ↦ Fin.elim0 s, rfl, fun _ ↦ one_ne_zero, fun _ ↦ hm₀_ne,
      fun s ↦ Fin.elim0 s, ?_, fun _ _ ↦ by rw [hsing]; exact Set.notMem_empty _, ?_,
      fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩, rfl, rfl⟩
    · rw [activeWallSupport_singleton, hD₀, Set.mem_ofPred_eq]; exact hQ.ne'
    · intro t ht; rw [activeWallSupport_singleton, hD₀, Set.mem_ofPred_eq,
        BrokenLine.straight_trajectory hi ρ Q m₀ t, show Set.range (BrokenLine.straight (R := R)
          Q m₀).breakTime = ∅ by ext u; simp [BrokenLine.straight],
        Set.mem_empty_iff_false, iff_false]
      exact (show c < hi.realCharacter (m j₀) (Q - t • i (ρ m₀)) by
        rw [map_sub, map_smul, smul_eq_mul]; rw [map_neg] at hvel; nlinarith).ne'

/-- Negative-chamber single-wall classification: when `m_ℝ(Q_-) < c` and `m_ℝ(-i(ρ(m₀))) < 0`, the
set of scattering broken lines with initial exponent `m₀` ending at `Q_-` equals the finite image
`singleWallBrokenLines hi ρ (m j₀) c Υpos Q_- m₀`. -/
theorem BrokenLine.setOf_isScatteringBrokenLine_singleWall_neg
    (hm : m j₀ ≠ 0) (hD₀ : D j₀ = {p : V | hi.realCharacter (m j₀) p = c})
    (hΥ : IsTangentialWallOperator hi d ρ ({j₀} : Finset J) D k Υ)
    {Υpos : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ}
    (hΥ_pos : ∀ p ∈ D j₀, ∀ v : V, hi.realCharacter (m j₀) v < 0 → Υ p v = Υpos)
    {m₀ : Γ} (hvel : hi.realCharacter (m j₀) (-i (ρ m₀)) < 0)
    (hsupp_dir : ∀ g₁ ∈ (Υpos (.single m₀ 1)).coeff.support, ρ g₁ ≠ 0)
    {Q : V} (hQ : hi.realCharacter (m j₀) Q < c) :
    {β : BrokenLine R Γ V | β.IsScatteringBrokenLine hi ρ ({j₀} : Finset J) D m Υ ∧
        β.initialExponent = m₀ ∧ β.endpoint = Q} =
      (singleWallBrokenLines hi ρ (m j₀) c Υpos Q m₀ : Set (BrokenLine R Γ V)) := by
  have hden_pos : 0 < hi.realCharacter (m j₀) (i (ρ m₀)) := by
    have hv := hvel; rw [map_neg] at hv; linarith
  set tStar := singleWallBreakTime hi ρ (m j₀) c Q m₀
  have htStar_neg := singleWallBreakTime_neg hQ hvel
  have htStar_mul : tStar * hi.realCharacter (m j₀) (i (ρ m₀)) = hi.realCharacter (m j₀) Q - c :=
    div_mul_cancel₀ _ hden_pos.ne'
  ext β; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_singleWallBrokenLines]; constructor
  · rintro ⟨hβ, hg₀, hQeq⟩; have hhit :
        ∀ t ≤ 0, β.trajectory hi ρ t ∈ activeWallSupport ({j₀} : Finset J) D ↔ t = tStar := by
      intro t ht; rw [activeWallSupport_singleton, hD₀, Set.mem_ofPred_eq,
        realCharacter_trajectory_singleWall hm hD₀ hΥ hβ t ht, hg₀, hQeq, map_neg]
      exact ⟨fun heq ↦ (eq_div_iff hden_pos.ne').mpr (by linarith), fun h ↦ by subst h; linarith⟩
    have hrange : Set.range β.breakTime = {tStar} := Set.ext fun t ↦
      ⟨fun ⟨s, hs⟩ ↦ Set.mem_singleton_iff.mpr <| hs ▸ (hhit (β.breakTime s) (hβ.2.1 s).le).mp
        ((hβ.2.2.2.2.2.2.2.2.1 _ (hβ.2.1 s).le).mpr ⟨s, rfl⟩),
       fun ht ↦ Set.mem_singleton_iff.mp ht ▸ (hβ.2.2.2.2.2.2.2.2.1 _ htStar_neg.le).mp
        ((hhit tStar htStar_neg.le).mpr rfl)⟩
    have hr : β.numBreaks = 1 := by
      rcases Nat.eq_zero_or_pos β.numBreaks with hr0 | hrpos
      · rcases (hrange ▸ rfl : tStar ∈ Set.range β.breakTime) with ⟨s, _⟩
        exact absurd s.2 (by omega)
      · by_contra hne1
        have ht₀ : β.breakTime ⟨0, hrpos⟩ = tStar := Set.mem_singleton_iff.mp (hrange ▸ ⟨_, rfl⟩)
        have ht₁ : β.breakTime ⟨1, by omega⟩ = tStar := Set.mem_singleton_iff.mp (hrange ▸ ⟨_, rfl⟩)
        linarith [hβ.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one : (⟨0, hrpos⟩ : Fin _) < ⟨1, by omega⟩)]
    let s₀ : Fin β.numBreaks := ⟨0, by omega⟩
    have hs₀_sc : s₀.succ = Fin.last β.numBreaks := by ext; simp [s₀, hr]
    have ht₀ : β.breakTime s₀ = tStar := Set.mem_singleton_iff.mp (hrange ▸ ⟨s₀, rfl⟩)
    have hcoeff₁ : β.terminalCoeff = (Υpos (.single m₀ 1)).coeff β.terminalExponent := by
      have hc_eq := hβ.2.2.2.2.2.2.2.2.2.2 s₀
      have hp₀_D : β.vertex s₀.castSucc ∈ D j₀ := by simpa using (hβ.vertex_castSucc_mem_sdiff s₀).1
      have hex₀ : β.exponent s₀.castSucc = m₀ := hg₀
      rwa [hΥ_pos _ hp₀_D _ (hex₀.symm ▸ hvel), hex₀, show β.coeff s₀.castSucc = 1 from hβ.2.2.1,
        hs₀_sc, ← BrokenLine.terminalCoeff_def, ← BrokenLine.terminalExponent_def] at hc_eq
    have hp₀_eq : β.vertex 0 = Q - tStar • i (ρ β.terminalExponent) := by
      have hcont := hβ.2.2.2.2.2.1 s₀
      rw [BrokenLine.extendedTime_castSucc, ht₀, hs₀_sc, BrokenLine.extendedTime_last,
        ← BrokenLine.endpoint_def, hQeq, ← BrokenLine.terminalExponent_def,
        show -(0 - tStar) = tStar by ring] at hcont
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hcont).symm
    exact ⟨β.terminalExponent, Finsupp.mem_support_iff.mpr (hcoeff₁ ▸ hβ.2.2.2.1 _),
      eq_singleWallCross_of_numBreaks_eq_one hr ht₀ hp₀_eq hQeq hβ.2.2.1 hcoeff₁ hg₀⟩
  · rintro ⟨g₁, hg₁_supp, rfl⟩
    exact ⟨isScatteringBrokenLine_singleWallCross hm hD₀ hΥ hΥ_pos hvel hQ hg₁_supp
      (hsupp_dir g₁ hg₁_supp), rfl, BrokenLine.singleWallCross_endpoint hi ρ (m j₀) c Υpos Q m₀ g₁⟩
end SingleWallClassification

/-! ### Concrete planar single-wall scattering witness -/
section PlanarWitness
private def planarIntCastLattice : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

private lemma isIntegralLattice_planarIntCast : Toric.IsIntegralLattice planarIntCastLattice :=
  let h1 := Toric.isIntegralLattice_of_basis (.singleton Unit ℤ) (.singleton Unit ℝ) (by simp)
  h1.prod h1

private def planarPositiveDegrees : PositiveDegrees (ℤ × ℤ) where
  monoid := { carrier := {n | 0 ≤ n.1 ∧ 0 ≤ n.2}, zero_mem' := ⟨le_rfl, le_rfl⟩
              add_mem' := fun ha hb ↦ ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩ }
  degree := AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ
  degree_pos := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ hne; change 0 < a + b
    rcases eq_or_lt_of_le ha with rfl | _ <;> rcases eq_or_lt_of_le hb with rfl | _
    · exact False.elim (hne rfl)
    all_goals omega
  finite_le k := ((Set.finite_Icc (0 : ℤ) k).prod (Set.finite_Icc (0 : ℤ) k)).subset
    fun ⟨a, b⟩ ⟨⟨ha, hb⟩, hd⟩ ↦ by change a + b ≤ k at hd; exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩

private noncomputable def planarWallPosOp :
    AddMonoidAlgebra ℚ (ℤ × ℤ) →ₗ[ℚ] AddMonoidAlgebra ℚ (ℤ × ℤ) :=
  LinearMap.id + { toFun := (· * .single (1, 0) 1)
                   map_add' := fun f₁ f₂ ↦ add_mul f₁ f₂ _, map_smul' := fun _ _ ↦ by simp }

private lemma planarWallPosOp_single (g : ℤ × ℤ) (r : ℚ) :
    planarWallPosOp (.single g r) = .single g r + .single (g + (1, 0)) r := by
  simp [planarWallPosOp, AddMonoidAlgebra.single_mul_single]

private lemma realCharacter_planarSnd :
    isIntegralLattice_planarIntCast.realCharacter (AddMonoidHom.snd ℤ ℤ) = LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarIntCast.eq_realCharacter fun _ ↦ by simp [planarIntCastLattice]).symm

/-- Concrete nontrivial planar (`ℝ × ℝ`, `ℤ × ℤ`, `R = ℚ`) witness on `{y = 0}` with `2`-term
wall-crossing operator `z^g ↦ z^g + z^{g + (1, 0)}`, exhibiting an unbent passage, a genuine bend,
a non-scattering broken line, and theta sum `z^{(0, 1)} + z^{(1, 1)}`. -/
theorem exists_planar_singleWall_unbent_and_genuineBend :
    ∃ (i : ℤ × ℤ →+ ℝ × ℝ) (hi : Toric.IsIntegralLattice i) (d : PositiveDegrees (ℤ × ℤ))
      (D : Unit → Set (ℝ × ℝ)) (m : Unit → (ℤ × ℤ →+ ℤ))
      (Υ : (ℝ × ℝ) → (ℝ × ℝ) → (AddMonoidAlgebra ℚ (ℤ × ℤ) →ₗ[ℚ] AddMonoidAlgebra ℚ (ℤ × ℤ)))
      (B : Finset (BrokenLine ℚ (ℤ × ℤ) (ℝ × ℝ)))
      (β_unbent β_bent β_bad : BrokenLine ℚ (ℤ × ℤ) (ℝ × ℝ)),
      IsTangentialWallOperator hi d (.id (ℤ × ℤ)) {()} D 1 Υ ∧
      (∀ β, (β.IsScatteringBrokenLine hi (.id (ℤ × ℤ)) {()} D m Υ ∧
          β.initialExponent = (0, 1) ∧ β.endpoint = (0, -1)) ↔ β ∈ B) ∧
      β_unbent ∈ B ∧ β_bent ∈ B ∧ β_unbent ≠ β_bent ∧
      β_unbent.genuineBendCount = 0 ∧ β_bent.genuineBendCount = 1 ∧
      ¬ β_bad.IsScatteringBrokenLine hi (.id (ℤ × ℤ)) {()} D m Υ ∧
      thetaSum B = .single (0, 1) 1 + .single (1, 1) 1 := by
  classical
  let hi := isIntegralLattice_planarIntCast; let d := planarPositiveDegrees
  let m₀_norm : ℤ × ℤ →+ ℤ := AddMonoidHom.snd ℤ ℤ
  let D : Unit → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | hi.realCharacter m₀_norm p = 0}
  let m : Unit → (ℤ × ℤ →+ ℤ) := fun _ ↦ m₀_norm
  let Υ : (ℝ × ℝ) → (ℝ × ℝ) → (AddMonoidAlgebra ℚ (ℤ × ℤ) →ₗ[ℚ] AddMonoidAlgebra ℚ (ℤ × ℤ)) :=
    fun p v ↦ if p ∈ D () ∧ hi.realCharacter m₀_norm v < 0 then planarWallPosOp else LinearMap.id
  have hm_ne : m () ≠ 0 := fun h0 ↦ by
    have hval := DFunLike.congr_fun h0 (0, 1); simp [m, m₀_norm] at hval
  have hΥ : IsTangentialWallOperator hi d (.id (ℤ × ℤ)) {()} D 1 Υ := by
    refine isTangentialWallOperator_singleHyperplane hi d (.id (ℤ × ℤ)) () hm_ne rfl Υ
      (fun p hp v ↦ by simp [Υ, hp]) (fun p hp v g g' hg' ↦ ?_)
    by_cases hv : hi.realCharacter m₀_norm v < 0
    · rw [Finsupp.mem_support_iff] at hg'
      simp only [Υ, hp, hv, and_self, ↓reduceIte, planarWallPosOp_single, add_sub_cancel_left,
        AddMonoidAlgebra.coeff_single] at hg'; have hg'eq : g + (1, 0) = g' := by
        by_contra hne; exact hg' (Finsupp.single_eq_of_ne (Ne.symm hne))
      exact ⟨(1, 0), ⟨by decide, by decide⟩, by decide, by change ((1 : ℤ) + 0) ≤ (1 : ℕ); omega,
        hg'eq.symm, by rw [realCharacter_planarSnd]; simp [planarIntCastLattice]⟩
    · simp [Υ, hp, hv] at hg'
  have hΥ_pos : ∀ p ∈ D (), ∀ v : ℝ × ℝ, hi.realCharacter (m ()) v < 0 → Υ p v = planarWallPosOp :=
    fun p hp v hv ↦ by simp [Υ, m, hp, hv]
  have hvel : hi.realCharacter (m ()) (-planarIntCastLattice (0, 1)) < 0 := by
    rw [realCharacter_planarSnd]; simp [planarIntCastLattice]
  have hQ : hi.realCharacter (m ()) (0, -1) < 0 := by rw [realCharacter_planarSnd]; norm_num
  have hsupp : (planarWallPosOp (.single (0, 1) (1 : ℚ))).coeff.support = {(0, 1), (1, 1)} := by
    rw [planarWallPosOp_single, show ((0, 1) : ℤ × ℤ) + (1, 0) = (1, 1) by ext <;> simp]; ext x
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne x (0, 1) with rfl | hx1; · simp
    rcases eq_or_ne x (1, 1) with rfl | hx2; · simp [hx1.symm]
    simp [hx1, hx2, hx1.symm, hx2.symm]
  have hsupp_dir : ∀ g₁ ∈ (planarWallPosOp (.single (0, 1) (1 : ℚ))).coeff.support,
      AddMonoidHom.id (ℤ × ℤ) g₁ ≠ 0 := by
    rw [hsupp]; rintro g₁ hg₁; rcases Finset.mem_insert.mp hg₁ with rfl | hg₁'; · decide
    rw [Finset.mem_singleton.mp hg₁']; decide
  let B := singleWallBrokenLines hi (.id (ℤ × ℤ)) m₀_norm 0 planarWallPosOp (0, -1) (0, 1)
  let cross := BrokenLine.singleWallCross hi (.id (ℤ × ℤ)) m₀_norm 0 planarWallPosOp (0, -1) (0, 1)
  let β_unbent := cross (0, 1); let β_bent := cross (1, 1)
  let β_bad : BrokenLine ℚ (ℤ × ℤ) (ℝ × ℝ) := BrokenLine.straight (0, 0) (0, 1)
  have hset := BrokenLine.setOf_isScatteringBrokenLine_singleWall_neg hm_ne rfl hΥ hΥ_pos hvel
    hsupp_dir hQ
  refine ⟨planarIntCastLattice, hi, d, D, m, Υ, B, β_unbent, β_bent, β_bad,
    hΥ, fun β ↦ by simpa [B] using Set.ext_iff.mp hset β,
    mem_singleWallBrokenLines.mpr ⟨(0, 1), by rw [hsupp]; simp, rfl⟩,
    mem_singleWallBrokenLines.mpr ⟨(1, 1), by rw [hsupp]; simp, rfl⟩,
    fun heq ↦ by simpa [β_unbent, β_bent, cross] using congrArg BrokenLine.terminalExponent heq,
    ?_, ?_, ?_, ?_⟩
  · rw [BrokenLine.genuineBendCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _
    rw [show s = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (Nat.lt_one_iff.mp s.2)]; decide
  · rw [BrokenLine.genuineBendCount_def, Finset.filter_true_of_mem fun s : Fin β_bent.numBreaks ↦
      fun _ ↦ by rw [show s = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (Nat.lt_one_iff.mp s.2)]; decide,
      Finset.card_univ, Fintype.card_fin]; rfl
  · exact fun hbad ↦ hbad.2.2.2.2.2.2.1 (by rw [activeWallSupport_singleton]; exact map_zero _)
  · rw [thetaSum_singleWallBrokenLines_eq, planarWallPosOp_single,
      show ((0, 1) : ℤ × ℤ) + (1, 0) = (1, 1) by ext <;> simp]
end PlanarWitness
end TauCeti
end
