module

public import PaperLib.Analysis.MetricGraph.OppositeMultiplicity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Finite-Weight Opposite Filtrations, Discretization Independence, and Sharp $2\delta$ Stability

This module develops canonical weight-filtered sublevel and superlevel submodules, grid-independent
opposite-filtration persistence diagrams in `AlgebraicTopology.PlanarDiagramSpace`, and the sharp
$2\delta$ planar $\ell_1$ bottleneck stability theorem:

- **Coordinate weight filtrations (`Submodule.sublevelSubmodule`,
  `Submodule.strictSublevelSubmodule`, `Submodule.superlevelSubmodule`,
  `Submodule.strictSuperlevelSubmodule`,
  `AlgebraicTopology.PlanarDiagramSpace.weightSublevelFiltration`,
  `AlgebraicTopology.PlanarDiagramSpace.weightSuperlevelFamily`)**:
  canonical closed and strict upward sublevel and downward superlevel submodules of a coordinate
  subspace $Z \le (E \to K)$ together with sorted finite filtrations over finite index sets $E$.
- **Grid-independent opposite-filtration diagrams and sharp $2\delta$ bottleneck stability
  (`AlgebraicTopology.PlanarDiagramSpace.ofOppositeWeightPair`,
  `AlgebraicTopology.PlanarDiagramSpace.ofOppositeFiltration_eq_ofOppositeWeightPair`,
  `AlgebraicTopology.PlanarDiagramSpace.dist_ofOppositeWeightPair_le_two_mul`)**:
  for any finite coordinate index type $E$, subspace $Z \le (E \to K)$ over a division ring $K$,
  and weight pairs $(M_1, m_1), (M_2, m_2) : (E \to \mathbb{R}) \times (E \to \mathbb{R})$ with
  $0 \le m_r(e) \le M_r(e)$ satisfying $|M_1(e) - M_2(e)| \le \delta$ and
  $|m_1(e) - m_2(e)| \le \delta$ ($\delta \ge 0$), the opposite-filtration persistence diagram is
  independent of the discretization grid and satisfies $\mathrm{dist}(\mathrm{Dg}_1, \mathrm{Dg}_2)
  \le 2\delta$.

## Main declarations

- `Submodule.supportFilterSubmodule`, `Submodule.sublevelSubmodule`,
  `Submodule.strictSublevelSubmodule`, `Submodule.superlevelSubmodule`,
  `Submodule.strictSuperlevelSubmodule`: support-filtered and closed/strict coordinate-weight
  sublevel and superlevel submodules of $Z \le (E \to K)$.
- `AlgebraicTopology.PlanarDiagramSpace.weightSublevelFiltration`,
  `AlgebraicTopology.PlanarDiagramSpace.weightSuperlevelFamily`,
  `AlgebraicTopology.PlanarDiagramSpace.weightDeathElderPairing`,
  `AlgebraicTopology.PlanarDiagramSpace.ofOppositeWeightPair`: canonical sorted filtrations,
  opposite elder-rule pairing, and persistence diagram in $\mathcal{D}_1$.
- `AlgebraicTopology.PlanarDiagramSpace.ofOppositeFiltration_eq_ofOppositeWeightPair`,
  `AlgebraicTopology.PlanarDiagramSpace.dist_ofOppositeWeightPair_le_two_mul`,
  `AlgebraicTopology.PlanarDiagramSpace.exists_zmod2_fin_two_ofOppositeWeightPair_nonempty`:
  discretization grid independence, sharp $2\delta$ planar $\ell_1$ bottleneck stability, and
  concrete `[Nontrivial]` witness over `ZMod 2`.
-/

@[expose] public section

namespace Submodule

section CoordinateWeightFiltrations

variable {K E : Type*} [Semiring K]

/-- Submodule $\{z \in Z \mid \forall e,\, z(e) \neq 0 \implies P(e)\}$ of vectors in a coordinate
subspace $Z \le (E \to K)$ whose support lies in $P$. -/
def supportFilterSubmodule (Z : Submodule K (E → K)) (P : E → Prop) : Submodule K Z where
  carrier := {z : Z | ∀ e : E, z.1 e ≠ 0 → P e}
  zero_mem' := fun _ h ↦ False.elim (h rfl)
  add_mem' := fun {x y} hx hy e hne ↦ by
    by_cases hxe : x.1 e = 0
    · exact hy e (fun hye ↦ hne (by change x.1 e + y.1 e = 0; rw [hxe, hye, add_zero]))
    · exact hx e hxe
  smul_mem' := fun c {x} hx e hne ↦
    hx e (fun hxe ↦ hne (by change c • x.1 e = 0; rw [hxe, smul_zero]))

/-- Carrier of `supportFilterSubmodule Z P` as the set of vectors in `Z` whose nonzero coordinates
satisfy `P`. -/
theorem supportFilterSubmodule_def (Z : Submodule K (E → K)) (P : E → Prop) :
    (supportFilterSubmodule Z P : Set Z) = {z : Z | ∀ e : E, z.1 e ≠ 0 → P e} := rfl

/-- Membership in `supportFilterSubmodule Z P` holds iff every nonzero coordinate of `z` satisfies
`P`. -/
@[grind =]
theorem mem_supportFilterSubmodule_iff {Z : Submodule K (E → K)} {P : E → Prop} {z : Z} :
    z ∈ supportFilterSubmodule Z P ↔ ∀ e : E, z.1 e ≠ 0 → P e := Iff.rfl

/-- Closed upward sublevel submodule $\{z \in Z \mid \forall e,\, z(e) \neq 0 \implies M(e) \le d\}$
of a coordinate subspace $Z \le (E \to K)$ at threshold $d \in \mathbb{R}$. -/
def sublevelSubmodule (Z : Submodule K (E → K)) (M : E → ℝ) (d : ℝ) : Submodule K Z :=
  supportFilterSubmodule Z (fun e ↦ M e ≤ d)

/-- Carrier of `sublevelSubmodule Z M d` as the set of vectors in `Z` whose nonzero coordinates
satisfy `M e ≤ d`. -/
theorem sublevelSubmodule_def (Z : Submodule K (E → K)) (M : E → ℝ) (d : ℝ) :
    (sublevelSubmodule Z M d : Set Z) = {z : Z | ∀ e : E, z.1 e ≠ 0 → M e ≤ d} := rfl

/-- Membership in `sublevelSubmodule Z M d` holds iff every nonzero coordinate `e` of `z` satisfies
`M e ≤ d`. -/
@[grind =]
theorem mem_sublevelSubmodule_iff {Z : Submodule K (E → K)} {M : E → ℝ} {d : ℝ} {z : Z} :
    z ∈ sublevelSubmodule Z M d ↔ ∀ e : E, z.1 e ≠ 0 → M e ≤ d := Iff.rfl

/-- Strict upward sublevel submodule $\{z \in Z \mid \forall e,\, z(e) \neq 0 \implies M(e) < d\}$
of a coordinate subspace $Z \le (E \to K)$ at threshold $d \in \mathbb{R}$. -/
def strictSublevelSubmodule (Z : Submodule K (E → K)) (M : E → ℝ) (d : ℝ) : Submodule K Z :=
  supportFilterSubmodule Z (fun e ↦ M e < d)

/-- Carrier of `strictSublevelSubmodule Z M d` as the set of vectors in `Z` whose nonzero
coordinates satisfy `M e < d`. -/
theorem strictSublevelSubmodule_def (Z : Submodule K (E → K)) (M : E → ℝ) (d : ℝ) :
    (strictSublevelSubmodule Z M d : Set Z) = {z : Z | ∀ e : E, z.1 e ≠ 0 → M e < d} := rfl

/-- Membership in `strictSublevelSubmodule Z M d` holds iff every nonzero coordinate `e` of `z`
satisfies `M e < d`. -/
@[grind =]
theorem mem_strictSublevelSubmodule_iff {Z : Submodule K (E → K)} {M : E → ℝ} {d : ℝ} {z : Z} :
    z ∈ strictSublevelSubmodule Z M d ↔ ∀ e : E, z.1 e ≠ 0 → M e < d := Iff.rfl

/-- Closed downward superlevel submodule
$\{z \in Z \mid \forall e,\, z(e) \neq 0 \implies b \le m(e)\}$ of a coordinate subspace
$Z \le (E \to K)$ at threshold $b \in \mathbb{R}$. -/
def superlevelSubmodule (Z : Submodule K (E → K)) (m : E → ℝ) (b : ℝ) : Submodule K Z :=
  supportFilterSubmodule Z (fun e ↦ b ≤ m e)

/-- Carrier of `superlevelSubmodule Z m b` as the set of vectors in `Z` whose nonzero coordinates
satisfy `b ≤ m e`. -/
theorem superlevelSubmodule_def (Z : Submodule K (E → K)) (m : E → ℝ) (b : ℝ) :
    (superlevelSubmodule Z m b : Set Z) = {z : Z | ∀ e : E, z.1 e ≠ 0 → b ≤ m e} := rfl

/-- Membership in `superlevelSubmodule Z m b` holds iff every nonzero coordinate `e` of `z`
satisfies `b ≤ m e`. -/
@[grind =]
theorem mem_superlevelSubmodule_iff {Z : Submodule K (E → K)} {m : E → ℝ} {b : ℝ} {z : Z} :
    z ∈ superlevelSubmodule Z m b ↔ ∀ e : E, z.1 e ≠ 0 → b ≤ m e := Iff.rfl

/-- Strict downward superlevel submodule
$\{z \in Z \mid \forall e,\, z(e) \neq 0 \implies b < m(e)\}$ of a coordinate subspace
$Z \le (E \to K)$ at threshold $b \in \mathbb{R}$. -/
def strictSuperlevelSubmodule (Z : Submodule K (E → K)) (m : E → ℝ) (b : ℝ) : Submodule K Z :=
  supportFilterSubmodule Z (fun e ↦ b < m e)

/-- Carrier of `strictSuperlevelSubmodule Z m b` as the set of vectors in `Z` whose nonzero
coordinates satisfy `b < m e`. -/
theorem strictSuperlevelSubmodule_def (Z : Submodule K (E → K)) (m : E → ℝ) (b : ℝ) :
    (strictSuperlevelSubmodule Z m b : Set Z) = {z : Z | ∀ e : E, z.1 e ≠ 0 → b < m e} := rfl

/-- Membership in `strictSuperlevelSubmodule Z m b` holds iff every nonzero coordinate `e` of `z`
satisfies `b < m e`. -/
@[grind =]
theorem mem_strictSuperlevelSubmodule_iff {Z : Submodule K (E → K)} {m : E → ℝ} {b : ℝ} {z : Z} :
    z ∈ strictSuperlevelSubmodule Z m b ↔ ∀ e : E, z.1 e ≠ 0 → b < m e := Iff.rfl

end CoordinateWeightFiltrations

end Submodule

namespace AlgebraicTopology

namespace PlanarDiagramSpace

section OppositeWeightStability

open Submodule

/-- Monotone rearrangement of coordinate upper weights $M : E \to \mathbb{R}$ over
$\mathrm{Fin}(\mathrm{card}\,E)$. -/
noncomputable def sortedMaxThresholds {E : Type*} [Fintype E] (M : E → ℝ) :
    Fin (Fintype.card E) →o ℝ where
  toFun :=
    let raw : Fin (Fintype.card E) → ℝ := M ∘ (Fintype.equivFin E).symm
    raw ∘ Tuple.sort raw
  monotone' := Tuple.monotone_sort _

/-- Definitional expansion of `sortedMaxThresholds M i` via `Tuple.sort` along
`Fintype.equivFin E`. -/
theorem sortedMaxThresholds_def {E : Type*} [Fintype E] (M : E → ℝ) (i : Fin (Fintype.card E)) :
    sortedMaxThresholds M i =
      (M ∘ (Fintype.equivFin E).symm)
        (Tuple.sort (M ∘ (Fintype.equivFin E).symm) i) := rfl

private theorem exists_sortedMaxThresholds_eq {E : Type*} [Fintype E] (M : E → ℝ) (e : E) :
    ∃ i : Fin (Fintype.card E), sortedMaxThresholds M i = M e := by
  refine ⟨(Tuple.sort (M ∘ (Fintype.equivFin E).symm)).symm (Fintype.equivFin E e), ?_⟩
  rw [sortedMaxThresholds_def]
  simp

/-- Monotone rearrangement of nonnegative coordinate lower weights $0 \le m(e)$ prepended by $0$
over $\mathrm{Fin}(\mathrm{card}\,E + 1)$. -/
noncomputable def sortedMinThresholds {E : Type*} [Fintype E]
    (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) :
    Fin (Fintype.card E + 1) →o ℝ where
  toFun :=
    let raw : Fin (Fintype.card E) → ℝ := m ∘ (Fintype.equivFin E).symm
    Fin.cases 0 (raw ∘ Tuple.sort raw)
  monotone' := fun x y ↦
    Fin.cases (fun _ ↦ Fin.cases le_rfl (fun _ ↦ hm _) y)
      (fun i ↦ Fin.cases (fun h ↦ False.elim (Nat.not_succ_le_zero i.1 h))
        (fun _ h ↦ Tuple.monotone_sort (m ∘ (Fintype.equivFin E).symm)
          (Fin.succ_le_succ_iff.mp h)) y) x

/-- Definitional expansion of `sortedMinThresholds m hm q` as `0` at index `0` and the sorted
coordinate weights `m` at successor indices. -/
theorem sortedMinThresholds_def {E : Type*} [Fintype E]
    (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (q : Fin (Fintype.card E + 1)) :
    sortedMinThresholds m hm q =
      Fin.cases 0
        ((m ∘ (Fintype.equivFin E).symm) ∘ Tuple.sort (m ∘ (Fintype.equivFin E).symm)) q := rfl

/-- The initial threshold `sortedMinThresholds m hm 0` equals `0`. -/
@[simp, grind =]
theorem sortedMinThresholds_zero {E : Type*} [Fintype E] (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) :
    sortedMinThresholds m hm 0 = 0 := rfl

private theorem exists_sortedMinThresholds_eq {E : Type*} [Fintype E]
    (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (e : E) :
    ∃ q : Fin (Fintype.card E + 1), sortedMinThresholds m hm q = m e := by
  refine ⟨((Tuple.sort (m ∘ (Fintype.equivFin E).symm)).symm (Fintype.equivFin E e)).succ, ?_⟩
  rw [sortedMinThresholds_def, Fin.cases_succ]
  simp

/-- Canonical finite upward sublevel filtration of a coordinate subspace $Z \le (E \to K)$ sorted
by $M : E \to \mathbb{R}$. -/
noncomputable def weightSublevelFiltration {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (M : E → ℝ) :
    FiniteFiltration K Z (Fintype.card E) where
  toOrderHom :=
    { toFun := Fin.cases ⊥ (fun i ↦ sublevelSubmodule Z M (sortedMaxThresholds M i))
      monotone' := fun a b ↦
        Fin.cases (fun _ ↦ bot_le) (fun i ↦
          Fin.cases (fun hab ↦ False.elim (Nat.not_succ_le_zero i.1 hab)) (fun j hab _ hz e he ↦
            (hz e he).trans ((sortedMaxThresholds M).monotone (Fin.succ_le_succ_iff.mp hab))) b) a }
  bot_eq := rfl
  top_eq := by
    rcases Nat.eq_zero_or_pos (Fintype.card E) with hcard | hpos
    · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
      rw [eq_top_iff]
      intro z _
      have hz0 : z = 0 := Subtype.ext (funext fun e ↦ isEmptyElim e)
      rw [hz0]
      exact Submodule.zero_mem _
    · let imax : Fin (Fintype.card E) := ⟨Fintype.card E - 1, Nat.sub_lt hpos zero_lt_one⟩
      have hlast : Fin.last (Fintype.card E) = imax.succ := Fin.ext (by dsimp [imax]; omega)
      let stepFn : Fin (Fintype.card E + 1) → Submodule K Z :=
        Fin.cases ⊥ (fun i ↦ sublevelSubmodule Z M (sortedMaxThresholds M i))
      change stepFn (Fin.last (Fintype.card E)) = ⊤
      have hstep : stepFn (Fin.last (Fintype.card E)) =
          sublevelSubmodule Z M (sortedMaxThresholds M imax) := by
        dsimp [stepFn]; rw [hlast, Fin.cases_succ]
      rw [hstep, eq_top_iff]
      intro z _ e _
      obtain ⟨j, hj⟩ := exists_sortedMaxThresholds_eq M e
      rw [← hj]
      exact (sortedMaxThresholds M).monotone (Fin.le_def.mpr (by dsimp [imax]; omega))

/-- Definitional expansion of `weightSublevelFiltration Z M k` as `⊥` at `0` and
`sublevelSubmodule Z M (sortedMaxThresholds M i)` at `i.succ`. -/
theorem weightSublevelFiltration_def {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (M : E → ℝ) (k : Fin (Fintype.card E + 1)) :
    weightSublevelFiltration Z M k =
      Fin.cases (⊥ : Submodule K Z)
        (fun i ↦ sublevelSubmodule Z M (sortedMaxThresholds M i)) k := rfl

/-- At successor index `i.succ`, `weightSublevelFiltration Z M` equals
`sublevelSubmodule Z M (sortedMaxThresholds M i)`. -/
@[simp, grind =]
theorem weightSublevelFiltration_succ {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (M : E → ℝ) (i : Fin (Fintype.card E)) :
    weightSublevelFiltration Z M i.succ = sublevelSubmodule Z M (sortedMaxThresholds M i) := rfl

/-- Canonical antitone downward superlevel family of a coordinate subspace $Z \le (E \to K)$
sorted by $0 \le m(e)$. -/
noncomputable def weightSuperlevelFamily {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e)
    (q : Fin (Fintype.card E + 1)) : Submodule K Z :=
  superlevelSubmodule Z m (sortedMinThresholds m hm q)

/-- Definitional evaluation of `weightSuperlevelFamily Z m hm q` as
`superlevelSubmodule Z m (sortedMinThresholds m hm q)`. -/
@[grind =]
theorem weightSuperlevelFamily_apply {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e)
    (q : Fin (Fintype.card E + 1)) :
    weightSuperlevelFamily Z m hm q = superlevelSubmodule Z m (sortedMinThresholds m hm q) := rfl

/-- At index `0`, `weightSuperlevelFamily Z m hm` equals `⊤` because all lower weights are
nonnegative. -/
@[simp, grind =]
theorem weightSuperlevelFamily_zero {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) :
    weightSuperlevelFamily Z m hm 0 = ⊤ := by
  rw [eq_top_iff]
  intro _ _ e _
  exact hm e

/-- `weightSuperlevelFamily Z m hm` is antitone in the threshold index $q$. -/
theorem antitone_weightSuperlevelFamily {K E : Type*} [Semiring K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) :
    Antitone (weightSuperlevelFamily Z m hm) :=
  fun _ _ hxy _ hz e he ↦ ((sortedMinThresholds m hm).monotone hxy).trans (hz e he)

/-- Compatibility inequality $s(q) \le t(i)$ whenever the restricted step multiplicity of
`weightSublevelFiltration` on `weightSuperlevelFamily` is positive. -/
theorem weightOppositeFiltration_compat {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e)
    (i : Fin (Fintype.card E)) (q : Fin (Fintype.card E + 1))
    (hpos : 0 < ((weightSublevelFiltration Z M).restrict
      (weightSuperlevelFamily Z m hm q)).stepMultiplicity i) :
    sortedMinThresholds m hm q ≤ sortedMaxThresholds M i := by
  have hnot_le :
      ¬ (weightSublevelFiltration Z M).restrict (weightSuperlevelFamily Z m hm q) i.succ ≤
        (weightSublevelFiltration Z M).restrict (weightSuperlevelFamily Z m hm q) i.castSucc := by
    intro hle
    have hfin := Submodule.finrank_mono hle
    rw [FiniteFiltration.stepMultiplicity_def] at hpos
    omega
  obtain ⟨z, hz_succ, hz_not_cast⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hz_ne : z.1.1 ≠ 0 := fun hz0 ↦ hz_not_cast (by
    have hzeq : z = 0 := Subtype.ext (Subtype.ext hz0)
    rw [hzeq]; exact Submodule.zero_mem _)
  have hex_e : ∃ e : E, z.1.1 e ≠ 0 := by
    by_contra! hall0
    exact hz_ne (funext hall0)
  obtain ⟨e, he⟩ := hex_e
  exact (z.2 e he).trans ((hmM e).trans (hz_succ e he))

/-- Canonical `Submodule.DeathElderPairing` of a finite-weight coordinate subspace $Z \le (E \to K)$
with weights $0 \le m(e) \le M(e)$. -/
noncomputable def weightDeathElderPairing {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e) :
    DeathElderPairing K Z (Fintype.card E) :=
  DeathElderPairing.ofOppositeFiltration
    (weightSublevelFiltration Z M)
    (sortedMaxThresholds M)
    (weightSuperlevelFamily Z m hm)
    (weightSuperlevelFamily_zero Z m hm)
    (sortedMinThresholds m hm)
    (weightOppositeFiltration_compat Z hm hmM)

/-- Definitional expansion of `weightDeathElderPairing Z hm hmM` as
`DeathElderPairing.ofOppositeFiltration` applied to `weightSublevelFiltration` and
`weightSuperlevelFamily`. -/
theorem weightDeathElderPairing_def {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e) :
    weightDeathElderPairing Z hm hmM =
      DeathElderPairing.ofOppositeFiltration
        (weightSublevelFiltration Z M)
        (sortedMaxThresholds M)
        (weightSuperlevelFamily Z m hm)
        (weightSuperlevelFamily_zero Z m hm)
        (sortedMinThresholds m hm)
        (weightOppositeFiltration_compat Z hm hmM) := rfl

/-- Canonical persistence diagram $\mathrm{Dg}(Z; M, m) \in \mathcal{D}_1$ of a finite-weight
coordinate subspace $Z \le (E \to K)$ with weights $0 \le m(e) \le M(e)$. -/
noncomputable def ofOppositeWeightPair {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e) :
    PlanarDiagramSpace :=
  ofFamily (weightDeathElderPairing Z hm hmM).pointFamily

/-- Definitional expansion of `ofOppositeWeightPair Z hm hmM` as `ofFamily` applied to the point
family of `weightDeathElderPairing Z hm hmM`. -/
theorem ofOppositeWeightPair_def {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e) :
    ofOppositeWeightPair Z hm hmM = ofFamily (weightDeathElderPairing Z hm hmM).pointFamily := rfl

private theorem exists_max_weight_of_ne_zero {K E : Type*} [Semiring K] [Fintype E]
    {Z : Submodule K (E → K)} (M : E → ℝ) {z : Z} (hz0 : z ≠ 0) :
    ∃ i : Fin (Fintype.card E),
      (∃ estar : E, z.1 estar ≠ 0 ∧ sortedMaxThresholds M i = M estar) ∧
      z ∈ weightSublevelFiltration Z M i.succ := by
  classical
  have hex : ∃ e : E, z.1 e ≠ 0 := by
    by_contra! hall
    exact hz0 (Subtype.ext (funext hall))
  let S : Finset E := Finset.univ.filter fun e ↦ z.1 e ≠ 0
  obtain ⟨e₀, he₀⟩ := hex
  obtain ⟨estar, hestar_S, hestar_max⟩ :=
    S.exists_max_image M ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨i, hi_eq⟩ := exists_sortedMaxThresholds_eq M estar
  refine ⟨i, ⟨estar, (Finset.mem_filter.mp hestar_S).2, hi_eq⟩, ?_⟩
  rw [weightSublevelFiltration_succ, mem_sublevelSubmodule_iff]
  intro e he
  rw [hi_eq]
  exact hestar_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)

private theorem exists_min_weight_of_ne_zero {K E : Type*} [Semiring K] [Fintype E]
    {Z : Submodule K (E → K)} (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) {z : Z} (hz0 : z ≠ 0) :
    ∃ q : Fin (Fintype.card E + 1),
      (∃ estar : E, z.1 estar ≠ 0 ∧ sortedMinThresholds m hm q = m estar) ∧
      z ∈ weightSuperlevelFamily Z m hm q := by
  classical
  have hex : ∃ e : E, z.1 e ≠ 0 := by
    by_contra! hall
    exact hz0 (Subtype.ext (funext hall))
  let S : Finset E := Finset.univ.filter fun e ↦ z.1 e ≠ 0
  obtain ⟨e₀, he₀⟩ := hex
  obtain ⟨estar, hestar_S, hestar_min⟩ :=
    S.exists_min_image m ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨q, hq_eq⟩ := exists_sortedMinThresholds_eq m hm estar
  refine ⟨q, ⟨estar, (Finset.mem_filter.mp hestar_S).2, hq_eq⟩, ?_⟩
  rw [weightSuperlevelFamily_apply, mem_superlevelSubmodule_iff]
  intro e he
  rw [hq_eq]
  exact hestar_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)

private theorem jumpSubmoduleLE_weightSublevelFiltration {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) (M : E → ℝ) (d : ℝ) :
    (weightSublevelFiltration Z M).jumpSubmoduleLE (sortedMaxThresholds M) d =
      sublevelSubmodule Z M d := by
  rw [FiniteFiltration.jumpSubmoduleLE_def]
  refine le_antisymm (iSup₂_le fun i hi _ hz e he ↦ (hz e he).trans hi) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · exact hz0.symm ▸ Submodule.zero_mem _
  · obtain ⟨i, ⟨estar, hestar, hi_eq⟩, hz_mem⟩ := exists_max_weight_of_ne_zero M hz0
    exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem (hi_eq.trans_le (hz estar hestar)) hz_mem)

private theorem jumpSubmoduleLT_weightSublevelFiltration {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) (M : E → ℝ) (d : ℝ) :
    (weightSublevelFiltration Z M).jumpSubmoduleLT (sortedMaxThresholds M) d =
      strictSublevelSubmodule Z M d := by
  rw [FiniteFiltration.jumpSubmoduleLT_def]
  refine le_antisymm (iSup₂_le fun i hi _ hz e he ↦ (hz e he).trans_lt hi) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · exact hz0.symm ▸ Submodule.zero_mem _
  · obtain ⟨i, ⟨estar, hestar, hi_eq⟩, hz_mem⟩ := exists_max_weight_of_ne_zero M hz0
    exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem (hi_eq.trans_lt (hz estar hestar)) hz_mem)

private theorem jumpSubmoduleGE_weightSuperlevelFamily {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (b : ℝ) :
    jumpSubmoduleGE (weightSuperlevelFamily Z m hm) (sortedMinThresholds m hm) b =
      superlevelSubmodule Z m b := by
  rw [jumpSubmoduleGE_def]
  refine le_antisymm (iSup₂_le fun q hq _ hz e he ↦ hq.trans (hz e he)) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · exact hz0.symm ▸ Submodule.zero_mem _
  · obtain ⟨q, ⟨estar, hestar, hq_eq⟩, hz_mem⟩ := exists_min_weight_of_ne_zero m hm hz0
    exact Submodule.mem_iSup_of_mem q
      (Submodule.mem_iSup_of_mem ((hz estar hestar).trans_eq hq_eq.symm) hz_mem)

private theorem jumpSubmoduleGT_weightSuperlevelFamily {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (b : ℝ) :
    jumpSubmoduleGT (weightSuperlevelFamily Z m hm) (sortedMinThresholds m hm) b =
      strictSuperlevelSubmodule Z m b := by
  rw [jumpSubmoduleGT_def]
  refine le_antisymm (iSup₂_le fun q hq _ hz e he ↦ hq.trans_le (hz e he)) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · exact hz0.symm ▸ Submodule.zero_mem _
  · obtain ⟨q, ⟨estar, hestar, hq_eq⟩, hz_mem⟩ := exists_min_weight_of_ne_zero m hm hz0
    exact Submodule.mem_iSup_of_mem q
      (Submodule.mem_iSup_of_mem ((hz estar hestar).trans_eq hq_eq.symm) hz_mem)

/-- **Discretization Grid Independence of Opposite-Filtration Persistence Diagrams**:
any discretization $(F, t; D, s)$ on $Z \le (E \to K)$ whose real-threshold jump subspaces coincide
with `sublevelSubmodule`, `strictSublevelSubmodule`, `superlevelSubmodule`, and
`strictSuperlevelSubmodule` yields the exact same diagram in `PlanarDiagramSpace` as
`ofOppositeWeightPair Z hm hmM`. -/
theorem ofOppositeFiltration_eq_ofOppositeWeightPair
    {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K))
    {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e)
    {k l : ℕ} (F : FiniteFiltration K Z k) (t : Fin k →o ℝ)
    (D : Fin (l + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    (s : Fin (l + 1) →o ℝ)
    (hcompat : ∀ (i : Fin k) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → s q ≤ t i)
    (hjumpSubmoduleLE : ∀ d : ℝ, F.jumpSubmoduleLE t d = sublevelSubmodule Z M d)
    (hjumpSubmoduleLT : ∀ d : ℝ, F.jumpSubmoduleLT t d = strictSublevelSubmodule Z M d)
    (hjumpSubmoduleGE : ∀ b : ℝ, jumpSubmoduleGE D s b = superlevelSubmodule Z m b)
    (hjumpSubmoduleGT : ∀ b : ℝ, jumpSubmoduleGT D s b = strictSuperlevelSubmodule Z m b) :
    ofFamily (DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily =
      ofOppositeWeightPair Z hm hmM := by
  classical
  apply offDiagMultiset_injective
  rw [ofOppositeWeightPair_def, offDiagMultiset_ofFamily, offDiagMultiset_ofFamily]
  ext ⟨b, d⟩
  by_cases hbd : b ≠ d
  · rw [DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq F t D hD0 hD s hcompat hbd,
      weightDeathElderPairing_def,
      DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq
        (weightSublevelFiltration Z M) (sortedMaxThresholds M)
        (weightSuperlevelFamily Z m hm) (weightSuperlevelFamily_zero Z m hm)
        (antitone_weightSuperlevelFamily Z m hm) (sortedMinThresholds m hm)
        (weightOppositeFiltration_compat Z hm hmM) hbd,
      hjumpSubmoduleLE d, hjumpSubmoduleLT d, hjumpSubmoduleGE b, hjumpSubmoduleGT b,
      jumpSubmoduleLE_weightSublevelFiltration Z M d,
      jumpSubmoduleLT_weightSublevelFiltration Z M d,
      jumpSubmoduleGE_weightSuperlevelFamily Z m hm b,
      jumpSubmoduleGT_weightSuperlevelFamily Z m hm b]
  · rw [AlgebraicTopology.offDiagMultiset_def, AlgebraicTopology.offDiagMultiset_def,
      Multiset.count_filter, Multiset.count_filter, ite_eq_right hbd, ite_eq_right hbd]

private theorem card_rect_weightDeathElderPairing
    {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K))
    {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e)
    {b₁ b₂ d₁ d₂ : ℝ} (hb : b₁ ≤ b₂) (hd : d₁ ≤ d₂) :
    let P := weightDeathElderPairing Z hm hmM
    Nat.card {slot : P.filtration.StepSlot //
        b₁ ≤ (P.pointFamily slot).1 ∧ (P.pointFamily slot).1 ≤ b₂ ∧
        d₁ ≤ (P.pointFamily slot).2 ∧ (P.pointFamily slot).2 ≤ d₂} =
      (Module.finrank K ↥(sublevelSubmodule Z M d₂ ⊓ superlevelSubmodule Z m b₁) -
        Module.finrank K ↥(strictSublevelSubmodule Z M d₁ ⊓ superlevelSubmodule Z m b₁)) -
      (Module.finrank K ↥(sublevelSubmodule Z M d₂ ⊓ strictSuperlevelSubmodule Z m b₂) -
        Module.finrank K ↥(strictSublevelSubmodule Z M d₁ ⊓ strictSuperlevelSubmodule Z m b₂)) := by
  intro P
  dsimp only [P]
  rw [weightDeathElderPairing_def]
  have h := DeathElderPairing.card_pointFamily_mem_rect_ofOppositeFiltration_eq
    (weightSublevelFiltration Z M) (sortedMaxThresholds M)
    (weightSuperlevelFamily Z m hm) (weightSuperlevelFamily_zero Z m hm)
    (antitone_weightSuperlevelFamily Z m hm) (sortedMinThresholds m hm)
    (weightOppositeFiltration_compat Z hm hmM) hb hd
  rw [jumpSubmoduleLE_weightSublevelFiltration, jumpSubmoduleLT_weightSublevelFiltration,
    jumpSubmoduleGE_weightSuperlevelFamily, jumpSubmoduleGT_weightSuperlevelFamily] at h
  exact h

private theorem card_rect_weightDeathElderPairing_le_of_shift
    {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K))
    {M m M' m' : E → ℝ}
    (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e)
    (hm' : ∀ e, 0 ≤ m' e) (hmM' : ∀ e, m' e ≤ M' e)
    {b₁ b₂ d₁ d₂ η : ℝ} (hb : b₁ ≤ b₂) (hd : d₁ ≤ d₂) (hη : 0 ≤ η)
    (hMax : ∀ e, |M e - M' e| ≤ η) (hMin : ∀ e, |m e - m' e| ≤ η) :
    let P := weightDeathElderPairing Z hm hmM
    let P' := weightDeathElderPairing Z hm' hmM'
    Nat.card {slot : P.filtration.StepSlot //
        b₁ ≤ (P.pointFamily slot).1 ∧ (P.pointFamily slot).1 ≤ b₂ ∧
        d₁ ≤ (P.pointFamily slot).2 ∧ (P.pointFamily slot).2 ≤ d₂} ≤
    Nat.card {slot : P'.filtration.StepSlot //
        b₁ - η ≤ (P'.pointFamily slot).1 ∧ (P'.pointFamily slot).1 ≤ b₂ + η ∧
        d₁ - η ≤ (P'.pointFamily slot).2 ∧ (P'.pointFamily slot).2 ≤ d₂ + η} := by
  intro P P'
  rw [card_rect_weightDeathElderPairing Z hm hmM hb hd,
    card_rect_weightDeathElderPairing Z hm' hmM' (by linarith) (by linarith)]
  exact rect_finrank_inf_mono_nat
    (fun _ hz e he ↦ by linarith [hz e he, (abs_sub_le_iff.mp (hMax e)).1])
    (fun _ hz e he ↦ by linarith [hz e he])
    (fun _ hz e he ↦ by linarith [hz e he, (abs_sub_le_iff.mp (hMax e)).2])
    (fun _ hz e he ↦ by linarith [hz e he, (abs_sub_le_iff.mp (hMin e)).2])
    (fun _ hz e he ↦ by linarith [hz e he])
    (fun _ hz e he ↦ by linarith [hz e he, (abs_sub_le_iff.mp (hMin e)).1])

private theorem exists_coord_gap_pos {ι : Type*} [Finite ι] (f : ι → ℝ × ℝ) :
    ∃ g₀ > 0, (∀ j₁ j₂ : ι, (f j₁).1 ≠ (f j₂).1 → g₀ ≤ |(f j₁).1 - (f j₂).1|) ∧
      (∀ j₁ j₂ : ι, (f j₁).2 ≠ (f j₂).2 → g₀ ≤ |(f j₁).2 - (f j₂).2|) := by
  classical
  cases nonempty_fintype ι
  let pts : Finset (ℝ × ℝ) := Finset.univ.image f
  let gaps : Finset ℝ :=
    ((pts ×ˢ pts).image (fun pq ↦ |pq.1.1 - pq.2.1|) ∪
      (pts ×ˢ pts).image (fun pq ↦ |pq.1.2 - pq.2.2|)).filter (fun x ↦ 0 < x)
  let g₀ : ℝ := if hne : gaps.Nonempty then gaps.min' hne else 1
  have hg₀_pos : 0 < g₀ := by
    dsimp only [g₀]
    split_ifs with hne
    · exact (Finset.mem_filter.mp (gaps.min'_mem hne)).2
    · exact zero_lt_one
  refine ⟨g₀, hg₀_pos, fun j₁ j₂ hne_b ↦ ?_, fun j₁ j₂ hne_d ↦ ?_⟩
  · have hmem : |(f j₁).1 - (f j₂).1| ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(f j₁, f j₂), Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),
           Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, rfl⟩),
       abs_pos.mpr (sub_ne_zero.mpr hne_b)⟩
    have hne : gaps.Nonempty := ⟨_, hmem⟩
    simp only [g₀, hne, ↓reduceDIte]
    exact gaps.min'_le _ hmem
  · have hmem : |(f j₁).2 - (f j₂).2| ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(f j₁, f j₂), Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),
           Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, rfl⟩),
       abs_pos.mpr (sub_ne_zero.mpr hne_d)⟩
    have hne : gaps.Nonempty := ⟨_, hmem⟩
    simp only [g₀, hne, ↓reduceDIte]
    exact gaps.min'_le _ hmem

private theorem exists_radius_dist_ofOppositeWeightPair_le_two_mul
    {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K))
    {M₀ m₀ : E → ℝ} (hm₀ : ∀ e, 0 ≤ m₀ e) (hmM₀ : ∀ e, m₀ e ≤ M₀ e) :
    ∃ r₀ > 0, ∀ {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e) {η : ℝ},
      0 ≤ η → η < r₀ →
      (∀ e, |M₀ e - M e| ≤ η) →
      (∀ e, |m₀ e - m e| ≤ η) →
      dist (ofOppositeWeightPair Z hm₀ hmM₀) (ofOppositeWeightPair Z hm hmM) ≤ 2 * η := by
  classical
  let P₀ := weightDeathElderPairing Z hm₀ hmM₀
  obtain ⟨g₀, hg₀_pos, hgap_b, hgap_d⟩ := exists_coord_gap_pos P₀.pointFamily
  refine ⟨g₀ / 4, by positivity, fun {M m} hm hmM {η} hη hη_lt hMax hMin ↦ ?_⟩
  let P := weightDeathElderPairing Z hm hmM
  let offPts₀ : Finset (ℝ × ℝ) :=
    (Finset.univ.image P₀.pointFamily).filter fun p ↦ p.1 ≠ p.2
  let BoxPred (p : ℝ × ℝ) (k : P.filtration.StepSlot) : Prop :=
    |p.1 - (P.pointFamily k).1| ≤ η ∧ |p.2 - (P.pointFamily k).2| ≤ η
  have hcard_eq : ∀ p : offPts₀,
      Fintype.card {j : P₀.filtration.StepSlot // P₀.pointFamily j = p.1} =
        Fintype.card {k : P.filtration.StepSlot // BoxPred p.1 k} := by
    rintro ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨himg, _⟩
    rcases Finset.mem_image.mp himg with ⟨j₀, _, rfl⟩
    let p₀ := P₀.pointFamily j₀
    change Fintype.card {j : P₀.filtration.StepSlot // P₀.pointFamily j = p₀} =
      Fintype.card {k : P.filtration.StepSlot // BoxPred p₀ k}
    rw [← Nat.card_eq_fintype_card (α := {j : P₀.filtration.StepSlot // P₀.pointFamily j = p₀}),
      ← Nat.card_eq_fintype_card (α := {k : P.filtration.StepSlot // BoxPred p₀ k})]
    have hfib₀ : Nat.card {j : P₀.filtration.StepSlot // P₀.pointFamily j = p₀} =
        Nat.card {j : P₀.filtration.StepSlot //
          p₀.1 ≤ (P₀.pointFamily j).1 ∧ (P₀.pointFamily j).1 ≤ p₀.1 ∧
          p₀.2 ≤ (P₀.pointFamily j).2 ∧ (P₀.pointFamily j).2 ≤ p₀.2} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
      rw [Prod.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm.le, h1.le, h2.symm.le, h2.le⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩⟩
    have hboxP : Nat.card {k : P.filtration.StepSlot // BoxPred p₀ k} =
        Nat.card {k : P.filtration.StepSlot //
          p₀.1 - η ≤ (P.pointFamily k).1 ∧ (P.pointFamily k).1 ≤ p₀.1 + η ∧
          p₀.2 - η ≤ (P.pointFamily k).2 ∧ (P.pointFamily k).2 ≤ p₀.2 + η} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)
      simp only [BoxPred, abs_sub_le_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    have hfib2η : Nat.card {j : P₀.filtration.StepSlot // P₀.pointFamily j = p₀} =
        Nat.card {j : P₀.filtration.StepSlot //
          (p₀.1 - η) - η ≤ (P₀.pointFamily j).1 ∧ (P₀.pointFamily j).1 ≤ (p₀.1 + η) + η ∧
          (p₀.2 - η) - η ≤ (P₀.pointFamily j).2 ∧ (P₀.pointFamily j).2 ≤ (p₀.2 + η) + η} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
      rw [Prod.ext_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
      rintro ⟨h1, h2, h3, h4⟩
      refine ⟨by_contra fun hne_b ↦ ?_, by_contra fun hne_d ↦ ?_⟩
      · have hg := hgap_b j j₀ hne_b
        have habs : |(P₀.pointFamily j).1 - p₀.1| ≤ 2 * η :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        linarith
      · have hg := hgap_d j j₀ hne_d
        have habs : |(P₀.pointFamily j).2 - p₀.2| ≤ 2 * η :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        linarith
    apply le_antisymm
    · rw [hfib₀, hboxP]
      exact card_rect_weightDeathElderPairing_le_of_shift Z hm₀ hmM₀ hm hmM
        (le_refl p₀.1) (le_refl p₀.2) hη hMax hMin
    · rw [hboxP, hfib2η]
      exact card_rect_weightDeathElderPairing_le_of_shift Z hm hmM hm₀ hmM₀
        (by linarith) (by linarith) hη
        (fun e ↦ by rw [abs_sub_comm]; exact hMax e)
        (fun e ↦ by rw [abs_sub_comm]; exact hMin e)
  let bijP : ∀ p : offPts₀,
      {j : P₀.filtration.StepSlot // P₀.pointFamily j = p.1} ≃
        {k : P.filtration.StepSlot // BoxPred p.1 k} :=
    fun p ↦ Fintype.equivOfCardEq (hcard_eq p)
  have hbox_disj : ∀ (p q : offPts₀) (k : P.filtration.StepSlot),
      BoxPred p.1 k → BoxPred q.1 k → p = q := by
    rintro ⟨_, hp⟩ ⟨_, hq⟩ k ⟨hbp, hdp⟩ ⟨hbq, hdq⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨jp, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).1 with ⟨jq, _, rfl⟩
    apply Subtype.ext
    have hb_eq : (P₀.pointFamily jp).1 = (P₀.pointFamily jq).1 := by_contra fun hne_b ↦ by
      have hg := hgap_b jp jq hne_b
      have htri := abs_sub_le (P₀.pointFamily jp).1 (P.pointFamily k).1 (P₀.pointFamily jq).1
      rw [abs_sub_comm (P.pointFamily k).1 (P₀.pointFamily jq).1] at htri
      linarith
    have hd_eq : (P₀.pointFamily jp).2 = (P₀.pointFamily jq).2 := by_contra fun hne_d ↦ by
      have hg := hgap_d jp jq hne_d
      have htri := abs_sub_le (P₀.pointFamily jp).2 (P.pointFamily k).2 (P₀.pointFamily jq).2
      rw [abs_sub_comm (P.pointFamily k).2 (P₀.pointFamily jq).2] at htri
      linarith
    exact Prod.ext hb_eq hd_eq
  let fwd (j : P₀.filtration.StepSlot) : Option P.filtration.StepSlot :=
    if hj : (P₀.pointFamily j).1 ≠ (P₀.pointFamily j).2 then
      let p : offPts₀ := ⟨P₀.pointFamily j,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩⟩
      some (bijP p ⟨j, rfl⟩).1
    else none
  let bwd (k : P.filtration.StepSlot) : Option P₀.filtration.StepSlot :=
    if hk : ∃ p : offPts₀, BoxPred p.1 k then
      let p := Classical.choose hk
      some ((bijP p).symm ⟨k, Classical.choose_spec hk⟩).1
    else none
  let matchPE : P₀.filtration.StepSlot ≃. P.filtration.StepSlot :=
    { toFun := fwd
      invFun := bwd
      inv := fun j k ↦ by
        dsimp only [fwd, bwd]
        constructor
        · intro hb
          split_ifs at hb with hk
          simp only [Option.some.injEq] at hb
          let p := Classical.choose hk
          let jSub := (bijP p).symm ⟨k, Classical.choose_spec hk⟩
          have hj_eq : j = jSub.1 := hb.symm
          subst hj_eq
          have hp_eq : P₀.pointFamily jSub.1 = p.1 := jSub.2
          have hj_nd : (P₀.pointFamily jSub.1).1 ≠ (P₀.pointFamily jSub.1).2 :=
            hp_eq.symm ▸ (Finset.mem_filter.mp p.2).2
          rw [dite_eq_left hj_nd]
          congr 1
          have hp_sub : (⟨P₀.pointFamily jSub.1,
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hj_nd⟩⟩ :
              offPts₀) = p := Subtype.ext hp_eq
          have hcongr : ∀ {p₁ p₂ : offPts₀} (hp₁₂ : p₁ = p₂)
              (x : {j' : P₀.filtration.StepSlot // P₀.pointFamily j' = p₁.1})
              (y : {j' : P₀.filtration.StepSlot // P₀.pointFamily j' = p₂.1}),
              x.1 = y.1 → (bijP p₁ x).1 = (bijP p₂ y).1 := by
            rintro p₁ _ rfl ⟨xv, _⟩ ⟨yv, _⟩ hxy; dsimp only at hxy; subst hxy; rfl
          rw [hcongr hp_sub _ jSub rfl, (bijP p).apply_symm_apply]
        · intro hf
          split_ifs at hf with hj
          simp only [Option.some.injEq] at hf
          let p : offPts₀ := ⟨P₀.pointFamily j,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩⟩
          let kSub := bijP p ⟨j, rfl⟩
          have hk_eq : k = kSub.1 := hf.symm
          subst hk_eq
          have hk_ex : ∃ q : offPts₀, BoxPred q.1 kSub.1 := ⟨p, kSub.2⟩
          rw [dite_eq_left hk_ex]
          congr 1
          have hq_eq : Classical.choose hk_ex = p :=
            hbox_disj (Classical.choose hk_ex) p kSub.1 (Classical.choose_spec hk_ex) kSub.2
          have hcongr : ∀ {p₁ p₂ : offPts₀} (hp₁₂ : p₁ = p₂)
              (x : {k' : P.filtration.StepSlot // BoxPred p₁.1 k'})
              (y : {k' : P.filtration.StepSlot // BoxPred p₂.1 k'}),
              x.1 = y.1 → ((bijP p₁).symm x).1 = ((bijP p₂).symm y).1 := by
            rintro p₁ _ rfl ⟨xv, _⟩ ⟨yv, _⟩ hxy; dsimp only at hxy; subst hxy; rfl
          rw [hcongr hq_eq _ kSub rfl, (bijP p).symm_apply_apply] }
  rw [ofOppositeWeightPair_def, ofOppositeWeightPair_def, dist_ofFamily]
  refine (planarBottleneckDist_le_planarMatchingCost _ _ matchPE).trans ?_
  refine planarMatchingCost_le_of_bounds (by positivity)
    (fun j k hjk ↦ ?_) (fun j hj_none ↦ ?_) (fun k hk_none ↦ ?_)
  · change fwd j = some k at hjk
    dsimp only [fwd] at hjk
    split_ifs at hjk with hj
    simp only [Option.some.injEq] at hjk
    subst hjk
    let p : offPts₀ := ⟨P₀.pointFamily j,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩⟩
    rcases (bijP p ⟨j, rfl⟩).2 with ⟨hb, hd⟩
    rw [planarL1Dist_def]
    linarith
  · change fwd j = none at hj_none
    dsimp only [fwd] at hj_none
    split_ifs at hj_none with hj
    push Not at hj
    rw [planarDiagL1Dist_of_mem_diagonal hj]
    positivity
  · change bwd k = none at hk_none
    dsimp only [bwd] at hk_none
    split_ifs at hk_none with hk
    have hle_2η : (P.pointFamily k).2 - (P.pointFamily k).1 ≤ 2 * η := by
      by_contra! hgt
      let pk := P.pointFamily k
      have hpos_k : 0 < Nat.card {k' : P.filtration.StepSlot //
          pk.1 ≤ (P.pointFamily k').1 ∧ (P.pointFamily k').1 ≤ pk.1 ∧
          pk.2 ≤ (P.pointFamily k').2 ∧ (P.pointFamily k').2 ≤ pk.2} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨k, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩, inferInstance⟩
      have hle_box₀ := card_rect_weightDeathElderPairing_le_of_shift Z hm hmM hm₀ hmM₀
        (le_refl pk.1) (le_refl pk.2) hη
        (fun e ↦ by rw [abs_sub_comm]; exact hMax e)
        (fun e ↦ by rw [abs_sub_comm]; exact hMin e)
      obtain ⟨⟨j, hb1, hb2, hd1, hd2⟩⟩ :=
        (Nat.card_pos_iff.mp (hpos_k.trans_le hle_box₀)).1
      have hj_nd : (P₀.pointFamily j).1 ≠ (P₀.pointFamily j).2 := fun heq ↦ by linarith
      let p : offPts₀ := ⟨P₀.pointFamily j,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj_nd⟩⟩
      exact hk ⟨p, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩,
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
    have hnn : 0 ≤ (P.pointFamily k).2 - (P.pointFamily k).1 :=
      sub_nonneg.mpr (P.pointFamily_fst_le_snd k)
    rw [planarDiagL1Dist_def, abs_of_nonneg hnn]
    exact hle_2η

private theorem dist_zero_one_le_of_locally_lipschitz {α : Type*} [PseudoMetricSpace α]
    (g : ℝ → α) (C : ℝ)
    (hloc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ r > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |t - s| < r → dist (g s) (g t) ≤ C * |t - s|) :
    dist (g 0) (g 1) ≤ C := by
  by_contra! hgt
  let K := dist (g 0) (g 1)
  let step (p : ℝ × ℝ) : ℝ × ℝ :=
    let mid := (p.1 + p.2) / 2
    if dist (g p.1) (g mid) ≥ dist (g mid) (g p.2) then (p.1, mid) else (mid, p.2)
  let ab : ℕ → ℝ × ℝ := fun n ↦ Nat.rec (0, 1) (fun _ p ↦ step p) n
  have hab_succ : ∀ n : ℕ, ab (n + 1) = step (ab n) := fun _ ↦ rfl
  have hab_props : ∀ n : ℕ,
      0 ≤ (ab n).1 ∧ (ab n).1 ≤ (ab n).2 ∧ (ab n).2 ≤ 1 ∧
      (ab n).2 - (ab n).1 = (1 / 2 : ℝ) ^ n ∧
      K * (1 / 2 : ℝ) ^ n ≤ dist (g (ab n).1) (g (ab n).2) := by
    intro n
    induction n with
    | zero => simp [ab, K]
    | succ k ih =>
      rcases ih with ⟨h0, hle, h1, hlen, hdist⟩
      rw [hab_succ]; dsimp only [step]
      let a := (ab k).1; let b := (ab k).2; let mid := (a + b) / 2
      have htri := dist_triangle (g a) (g mid) (g b)
      split_ifs with hge
      · refine ⟨h0, by dsimp [mid]; linarith, by dsimp [mid]; linarith, ?_, ?_⟩
        · dsimp [mid]; rw [pow_succ]; linarith
        · rw [pow_succ]; linarith
      · refine ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith, h1, ?_, ?_⟩
        · dsimp [mid]; rw [pow_succ]; linarith
        · rw [pow_succ]; linarith
  have ha_mono : Monotone (fun n ↦ (ab n).1) := monotone_nat_of_le_succ fun n ↦ by
    rw [hab_succ]; dsimp only [step]
    have hle := (hab_props n).2.1
    split_ifs <;> linarith
  have hb_anti : Antitone (fun n ↦ (ab n).2) := antitone_nat_of_succ_le fun n ↦ by
    rw [hab_succ]; dsimp only [step]
    have hle := (hab_props n).2.1
    split_ifs <;> linarith
  let sStar := ⨆ n : ℕ, (ab n).1
  have hs_bdd : BddAbove (Set.range fun n : ℕ ↦ (ab n).1) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hab_props n).2.1.trans (hab_props n).2.2.1⟩
  have ha_le_s : ∀ n, (ab n).1 ≤ sStar := fun n ↦ le_ciSup hs_bdd n
  have hs_le_b : ∀ n, sStar ≤ (ab n).2 := fun n ↦ ciSup_le fun m ↦ by
    rcases le_total m n with hmn | hnm
    · exact (ha_mono hmn).trans (hab_props n).2.1
    · exact (hab_props m).2.1.trans (hb_anti hnm)
  have hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hab_props 0).1.trans (ha_le_s 0), (hs_le_b 0).trans (hab_props 0).2.2.1⟩
  obtain ⟨r, hr_pos, hball⟩ := hloc sStar hs_mem
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have ha_in : (ab n).1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hab_props n).1, (hab_props n).2.1.trans (hab_props n).2.2.1⟩
  have hb_in : (ab n).2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hab_props n).1.trans (hab_props n).2.1, (hab_props n).2.2.1⟩
  have ha_dist : |(ab n).1 - sStar| < r := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha_le_s n))]
    linarith [hs_le_b n, (hab_props n).2.2.2.1]
  have hb_dist : |(ab n).2 - sStar| < r := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hs_le_b n))]
    linarith [ha_le_s n, (hab_props n).2.2.2.1]
  have hd1 := hball (ab n).1 ha_in ha_dist
  have hd2 := hball (ab n).2 hb_in hb_dist
  have htri : dist (g (ab n).1) (g (ab n).2) ≤ C * (1 / 2 : ℝ) ^ n := by
    calc dist (g (ab n).1) (g (ab n).2)
        ≤ dist (g (ab n).1) (g sStar) + dist (g sStar) (g (ab n).2) := dist_triangle _ _ _
      _ = dist (g sStar) (g (ab n).1) + dist (g sStar) (g (ab n).2) := by rw [dist_comm]
      _ ≤ C * |(ab n).1 - sStar| + C * |(ab n).2 - sStar| := add_le_add hd1 hd2
      _ = C * ((sStar - (ab n).1) + ((ab n).2 - sStar)) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha_le_s n)),
            abs_of_nonneg (sub_nonneg.mpr (hs_le_b n))]; ring
      _ = C * (1 / 2 : ℝ) ^ n := by rw [← (hab_props n).2.2.2.1]; ring
  have hlow := (hab_props n).2.2.2.2
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

private theorem ofOppositeWeightPair_congr {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K))
    {M₁ m₁ M₂ m₂ : E → ℝ}
    (hm₁ : ∀ e, 0 ≤ m₁ e) (hmM₁ : ∀ e, m₁ e ≤ M₁ e)
    (hm₂ : ∀ e, 0 ≤ m₂ e) (hmM₂ : ∀ e, m₂ e ≤ M₂ e)
    (hM : M₁ = M₂) (hm : m₁ = m₂) :
    ofOppositeWeightPair Z hm₁ hmM₁ = ofOppositeWeightPair Z hm₂ hmM₂ := by
  subst hM hm; rfl

/-- **Abstract Finite-Weight Opposite-Filtration Sharp $2\delta$ Bottleneck Stability**:
for any finite coordinate index type $E$, subspace $Z \le (E \to K)$ over a division ring $K$
(in particular $Z \le (E \to \mathbb{Z}/2\mathbb{Z})$), and two weight pairs
$(M_1, m_1), (M_2, m_2) : (E \to \mathbb{R}) \times (E \to \mathbb{R})$ with
$0 \le m_r(e) \le M_r(e)$ satisfying $|M_1(e) - M_2(e)| \le \delta$ and
$|m_1(e) - m_2(e)| \le \delta$ for all $e \in E$ ($\delta \ge 0$),
$\mathrm{dist}(\mathrm{Dg}(Z; M_1, m_1), \mathrm{Dg}(Z; M_2, m_2)) \le 2\delta$. -/
theorem dist_ofOppositeWeightPair_le_two_mul
    {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K))
    {M₁ m₁ M₂ m₂ : E → ℝ}
    (hm₁ : ∀ e, 0 ≤ m₁ e) (hmM₁ : ∀ e, m₁ e ≤ M₁ e)
    (hm₂ : ∀ e, 0 ≤ m₂ e) (hmM₂ : ∀ e, m₂ e ≤ M₂ e)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hMax : ∀ e : E, |M₁ e - M₂ e| ≤ δ)
    (hMin : ∀ e : E, |m₁ e - m₂ e| ≤ δ) :
    dist (ofOppositeWeightPair Z hm₁ hmM₁) (ofOppositeWeightPair Z hm₂ hmM₂) ≤ 2 * δ := by
  let clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)
  have hc_mem : ∀ s : ℝ, 0 ≤ clamp01 s ∧ clamp01 s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc_id : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp01 s = s := fun s hs ↦ by
    simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]
  let MS (s : ℝ) (e : E) : ℝ := (1 - clamp01 s) * M₁ e + clamp01 s * M₂ e
  let mS (s : ℝ) (e : E) : ℝ := (1 - clamp01 s) * m₁ e + clamp01 s * m₂ e
  have hmS : ∀ (s : ℝ) (e : E), 0 ≤ mS s e := fun s e ↦ by
    have hc := hc_mem s
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) (hm₁ e)) (mul_nonneg hc.1 (hm₂ e))
  have hmMS : ∀ (s : ℝ) (e : E), mS s e ≤ MS s e := fun s e ↦ by
    have hc := hc_mem s
    exact add_le_add (mul_le_mul_of_nonneg_left (hmM₁ e) (sub_nonneg.mpr hc.2))
      (mul_le_mul_of_nonneg_left (hmM₂ e) hc.1)
  let g (s : ℝ) : PlanarDiagramSpace := ofOppositeWeightPair Z (hmS s) (hmMS s)
  have hg0 : g 0 = ofOppositeWeightPair Z hm₁ hmM₁ :=
    ofOppositeWeightPair_congr Z (hmS 0) (hmMS 0) hm₁ hmM₁
      (by ext e; simp [MS, clamp01]) (by ext e; simp [mS, clamp01])
  have hg1 : g 1 = ofOppositeWeightPair Z hm₂ hmM₂ :=
    ofOppositeWeightPair_congr Z (hmS 1) (hmMS 1) hm₂ hmM₂
      (by ext e; simp [MS, clamp01]) (by ext e; simp [mS, clamp01])
  rw [← hg0, ← hg1]
  refine dist_zero_one_le_of_locally_lipschitz g (2 * δ) fun s hs ↦ ?_
  obtain ⟨r₀, hr₀_pos, hball⟩ := exists_radius_dist_ofOppositeWeightPair_le_two_mul
    Z (hmS s) (hmMS s)
  refine ⟨r₀ / (δ + 1), div_pos hr₀_pos (by linarith), fun t ht hts ↦ ?_⟩
  have hη_nn : 0 ≤ δ * |t - s| := mul_nonneg hδ (abs_nonneg _)
  have hη_lt : δ * |t - s| < r₀ := by
    have hmul : (δ + 1) * |t - s| < r₀ := (lt_div_iff₀' (by linarith : 0 < δ + 1)).mp hts
    nlinarith [abs_nonneg (t - s)]
  have hMax_st : ∀ e, |MS s e - MS t e| ≤ δ * |t - s| := fun e ↦ by
    have heq : MS s e - MS t e = (t - s) * (M₁ e - M₂ e) := by
      dsimp only [MS]; rw [hc_id s hs, hc_id t ht]; ring
    rw [heq, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMax e) (abs_nonneg _)
  have hMin_st : ∀ e, |mS s e - mS t e| ≤ δ * |t - s| := fun e ↦ by
    have heq : mS s e - mS t e = (t - s) * (m₁ e - m₂ e) := by
      dsimp only [mS]; rw [hc_id s hs, hc_id t ht]; ring
    rw [heq, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMin e) (abs_nonneg _)
  have hb := hball (hmS t) (hmMS t) hη_nn hη_lt hMax_st hMin_st
  linarith

/-- Non-vacuity witness on `ZMod 2` over `Fin 2`: perturbing weights $(M_1, m_1) = (3, 1)$ and
$(M_2, m_2) = (4, 0)$ by $\delta = 1$ on $Z = \{z \in \mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z}
\mid z(0) + z(1) = 0\}$ yields a non-empty persistence diagram within planar $\ell_1$ bottleneck
distance $2\delta = 2$. -/
theorem exists_zmod2_fin_two_ofOppositeWeightPair_nonempty :
    let Z : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
      LinearMap.ker
        ({ toFun := fun v ↦ v 0 + v 1
           map_add' := fun u v ↦ by dsimp; ring
           map_smul' := fun c v ↦ by change c * v 0 + c * v 1 = c * (v 0 + v 1); ring } :
          (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    let M₁ : Fin 2 → ℝ := ![3, 3]
    let m₁ : Fin 2 → ℝ := ![1, 1]
    let M₂ : Fin 2 → ℝ := ![4, 4]
    let m₂ : Fin 2 → ℝ := ![0, 0]
    ∃ (hm₁ : ∀ e, 0 ≤ m₁ e) (hmM₁ : ∀ e, m₁ e ≤ M₁ e)
      (hm₂ : ∀ e, 0 ≤ m₂ e) (hmM₂ : ∀ e, m₂ e ≤ M₂ e),
      (∀ e, |M₁ e - M₂ e| ≤ 1) ∧ (∀ e, |m₁ e - m₂ e| ≤ 1) ∧
      dist (ofOppositeWeightPair Z hm₁ hmM₁) (ofOppositeWeightPair Z hm₂ hmM₂) ≤ 2 ∧
      ofOppositeWeightPair Z hm₁ hmM₁ ≠ empty := by
  intro Z M₁ m₁ M₂ m₂
  have hm₁ : ∀ e, 0 ≤ m₁ e := Fin.forall_fin_two.mpr ⟨by norm_num [m₁], by norm_num [m₁]⟩
  have hmM₁ : ∀ e, m₁ e ≤ M₁ e :=
    Fin.forall_fin_two.mpr ⟨by norm_num [m₁, M₁], by norm_num [m₁, M₁]⟩
  have hm₂ : ∀ e, 0 ≤ m₂ e := Fin.forall_fin_two.mpr ⟨by norm_num [m₂], by norm_num [m₂]⟩
  have hmM₂ : ∀ e, m₂ e ≤ M₂ e :=
    Fin.forall_fin_two.mpr ⟨by norm_num [m₂, M₂], by norm_num [m₂, M₂]⟩
  have hM_bd : ∀ e, |M₁ e - M₂ e| ≤ 1 :=
    Fin.forall_fin_two.mpr ⟨by norm_num [M₁, M₂], by norm_num [M₁, M₂]⟩
  have hm_bd : ∀ e, |m₁ e - m₂ e| ≤ 1 :=
    Fin.forall_fin_two.mpr ⟨by norm_num [m₁, m₂], by norm_num [m₁, m₂]⟩
  refine ⟨hm₁, hmM₁, hm₂, hmM₂, hM_bd, hm_bd, ?_, ?_⟩
  · simpa using dist_ofOppositeWeightPair_le_two_mul Z hm₁ hmM₁ hm₂ hmM₂ zero_le_one hM_bd hm_bd
  · intro hemp
    have hcnt := congrArg (Multiset.count (1, 3) ∘ offDiagMultiset) hemp
    dsimp only [Function.comp_apply] at hcnt
    rw [offDiagMultiset_empty, Multiset.count_zero, ofOppositeWeightPair_def,
      offDiagMultiset_ofFamily, weightDeathElderPairing_def,
      DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq
        (weightSublevelFiltration Z M₁) (sortedMaxThresholds M₁)
        (weightSuperlevelFamily Z m₁ hm₁) (weightSuperlevelFamily_zero Z m₁ hm₁)
        (antitone_weightSuperlevelFamily Z m₁ hm₁) (sortedMinThresholds m₁ hm₁)
        (weightOppositeFiltration_compat Z hm₁ hmM₁) (by norm_num : (1 : ℝ) ≠ 3),
      jumpSubmoduleLE_weightSublevelFiltration, jumpSubmoduleLT_weightSublevelFiltration,
      jumpSubmoduleGE_weightSuperlevelFamily, jumpSubmoduleGT_weightSuperlevelFamily] at hcnt
    have hle_top : sublevelSubmodule Z M₁ 3 = ⊤ := by
      rw [eq_top_iff]; intro _ _ e _; revert e
      exact Fin.forall_fin_two.mpr ⟨by norm_num [M₁], by norm_num [M₁]⟩
    have hlt_bot : strictSublevelSubmodule Z M₁ 3 = ⊥ := by
      rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]; ext e
      by_contra hne; have hlt := hz e hne
      fin_cases e <;> norm_num [M₁] at hlt
    have hwge_top : superlevelSubmodule Z m₁ 1 = ⊤ := by
      rw [eq_top_iff]; intro _ _ e _; revert e
      exact Fin.forall_fin_two.mpr ⟨by norm_num [m₁], by norm_num [m₁]⟩
    have hwgt_bot : strictSuperlevelSubmodule Z m₁ 1 = ⊥ := by
      rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]; ext e
      by_contra hne; have hgt := hz e hne
      fin_cases e <;> norm_num [m₁] at hgt
    rw [hle_top, hlt_bot, hwge_top, hwgt_bot, top_inf_eq, inf_bot_eq, bot_inf_eq,
      finrank_bot, finrank_top] at hcnt
    let v11 : Z := ⟨![1, 1], by change (1 : ZMod 2) + 1 = 0; decide⟩
    have hv11_ne : v11 ≠ 0 := fun h ↦
      one_ne_zero (congrFun (congrArg Subtype.val h) 0)
    have hpos_dim : 0 < Module.finrank (ZMod 2) Z :=
      Module.finrank_pos_iff.mpr ⟨0, v11, hv11_ne.symm⟩
    omega

end OppositeWeightStability

end PlanarDiagramSpace

end AlgebraicTopology
