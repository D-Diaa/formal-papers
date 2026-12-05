module

public import Mathlib.Data.EReal.Operations
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.RingTheory.NovikovModule.Topology

/-!
# Action Filtrations, Non-Archimedean Chain Levels, and Boundary Depth

For a ring $R$, a generator type $S$, and a potential $F \colon S \to \mathbb{R}$, this module
develops the extended action level $\ell_F(a) \in \overline{\mathbb{R}}$, the sublevel
$R$-submodule filtration $\mathcal{F}^{\le c}_R(F)$, level-shifting linear maps, filtered Floer
homology $\mathrm{HF}^{\le c}(d, F)$, and Usher's boundary depth $\beta(d, F) \in [0, +\infty]$ on
the completed Novikov module `TauCeti.NovikovModule R F`, including ultrametric laws, Novikov
scalar order bounds on $H$-torsors, continuation interleaving, boundary-depth stability under
shifted chain homotopies, topological closedness of $\mathrm{im}(d)$ under finite boundary depth,
and `[Nontrivial]` separating witnesses.

## Main declarations

- `TauCeti.NovikovModule.actionLevel`, `TauCeti.NovikovModule.exists_mem_support_actionLevel_eq`,
  `TauCeti.NovikovModule.actionLevel_add_le`, `TauCeti.NovikovModule.actionLevel_add_eq_max_of_ne`,
  `TauCeti.NovikovModule.actionLevel_smul_eq_of_nonZeroDivisor`,
  `TauCeti.NovikovModule.actionLevel_novikovSMul_le`: extended action level and ultrametric laws.
- `TauCeti.NovikovModule.actionSublevel`, `TauCeti.NovikovModule.ShiftsActionBy`,
  `TauCeti.NovikovModule.PreservesActionFiltration`,
  `TauCeti.NovikovModule.shiftsActionBy_iff_actionLevel_le`,
  `TauCeti.NovikovModule.shiftsActionBy_kernelMap`,
  `TauCeti.NovikovModule.actionLevel_kernelMap_le`,
  `TauCeti.NovikovModule.kernelProduct_mem_actionSublevel`,
  `TauCeti.NovikovModule.actionLevel_kernelProduct_le`: sublevel submodules and level shifts.
- `TauCeti.NovikovModule.sublevelCycles`, `TauCeti.NovikovModule.sublevelBoundaries`,
  `TauCeti.NovikovModule.sublevelBoundariesInCycles`, `TauCeti.NovikovModule.FilteredHomology`,
  `TauCeti.NovikovModule.filteredHomologyMk`, `TauCeti.NovikovModule.filteredPersistenceMap`,
  `TauCeti.NovikovModule.filteredToHomology`, `TauCeti.NovikovModule.filteredHomologyMap`,
  `TauCeti.NovikovModule.filteredHomologyMap_comp_eq_filteredPersistenceMap`: filtered homology and
  continuation interleaving.
- `TauCeti.NovikovModule.HasBoundaryDepthBound`, `TauCeti.NovikovModule.boundaryDepth`,
  `TauCeti.NovikovModule.hasBoundaryDepthBound_iff_ker_filteredToHomology_le`,
  `TauCeti.NovikovModule.hasBoundaryDepthBound_of_shifted_homotopy`,
  `TauCeti.NovikovModule.boundaryDepth_le_add_of_shifted_homotopy`,
  `TauCeti.NovikovModule.boundaryDepth_le_add_of_shifted_homotopy_symm`,
  `TauCeti.NovikovModule.isClosed_range_of_hasBoundaryDepthBound`,
  `TauCeti.NovikovModule.mem_range_of_approx_of_hasBoundaryDepthBound`: boundary depth, stability,
  and closedness of boundaries.
- `TauCeti.NovikovModule.finTwoDifferential`: `[Nontrivial]` witness with boundary depth $1$.
-/
@[expose] public section

noncomputable section

open Function Set Filter Topology
open scoped ENNReal

namespace TauCeti.NovikovModule

section Instances

variable {R S : Type*}

/-- Direct `AddCommMonoid` instance on `NovikovModule R F` for nested quotient synthesis. -/
instance instAddCommMonoid [Semiring R] {F : S → ℝ} : AddCommMonoid (NovikovModule R F) :=
  (NovikovModule R F).addCommMonoid

/-- Direct `Module R` instance on `NovikovModule R F` for nested quotient synthesis. -/
instance instModule [Semiring R] {F : S → ℝ} : Module R (NovikovModule R F) :=
  (NovikovModule R F).module

/-- Direct `AddCommGroup` instance on `NovikovModule R F` for `homology` and `FilteredHomology`. -/
instance instAddCommGroup [Ring R] {F : S → ℝ} : AddCommGroup (NovikovModule R F) :=
  (NovikovModule R F).addCommGroup

end Instances

/-! ### Extended action level and ultrametric calculus -/

section ActionLevelSemiring

variable {R S : Type*} [Semiring R] {F : S → ℝ}

/-- The extended action level $\ell_F(a) = \sup\{(F(s) : \overline{\mathbb{R}}) \mid a(s) \neq 0\}$
of $a \in \mathrm{Nov}_R(F)$, valued in `EReal` with $\ell_F(0) = \bot$. -/
def actionLevel (a : NovikovModule R F) : EReal :=
  sSup ((fun s ↦ (F s : EReal)) '' Function.support a.val)

/-- Definitional characterization of `actionLevel`. -/
theorem actionLevel_def (a : NovikovModule R F) :
    actionLevel a = sSup ((fun s ↦ (F s : EReal)) '' Function.support a.val) := rfl

/-- The extended action level of `0` is `⊥` ($-\infty$). -/
@[simp, grind =]
theorem actionLevel_zero : actionLevel (0 : NovikovModule R F) = ⊥ := by simp [actionLevel]

/-- Every generator $s$ in the support of $a$ has potential bounded above by `actionLevel a`. -/
theorem le_actionLevel_of_ne_zero {a : NovikovModule R F} {s : S} (hs : a.val s ≠ 0) :
    (F s : EReal) ≤ actionLevel a := le_sSup ⟨s, hs, rfl⟩

/-- Any coordinate $s$ whose potential strictly exceeds `actionLevel a` vanishes on $a$. -/
theorem eq_zero_of_actionLevel_lt {a : NovikovModule R F} {s : S}
    (hs : actionLevel a < (F s : EReal)) : a.val s = 0 :=
  by_contra fun hne ↦ (le_actionLevel_of_ne_zero hne).not_gt hs

/-- The extended action level equals `⊥` ($-\infty$) if and only if $a = 0$. -/
@[simp, grind =]
theorem actionLevel_eq_bot_iff {a : NovikovModule R F} : actionLevel a = ⊥ ↔ a = 0 :=
  ⟨fun h ↦ Subtype.ext <| funext fun s ↦ eq_zero_of_actionLevel_lt (h ▸ EReal.bot_lt_coe (F s)),
   fun h ↦ h ▸ actionLevel_zero⟩

/-- The extended action level differs from `⊥` if and only if $a \neq 0$. -/
theorem actionLevel_ne_bot_iff {a : NovikovModule R F} : actionLevel a ≠ ⊥ ↔ a ≠ 0 :=
  actionLevel_eq_bot_iff.not

/-- Every nonzero $a \in \mathrm{Nov}_R(F)$ attains its extended action level on its support. -/
theorem exists_mem_support_actionLevel_eq {a : NovikovModule R F} (ha : a ≠ 0) :
    ∃ s, a.val s ≠ 0 ∧ actionLevel a = (F s : EReal) := by
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, a.val s₁ ≠ 0 := by by_contra! h; exact ha (Subtype.ext (funext h))
  obtain ⟨s₀, hs₀, hmax⟩ :=
    Set.Finite.exists_maximalFor F _ (finite_ge a (F s₁)) ⟨s₁, hs₁, le_rfl⟩
  refine ⟨s₀, hs₀.1, le_antisymm ?_ (le_actionLevel_of_ne_zero hs₀.1)⟩
  rw [actionLevel, sSup_le_iff]
  rintro _ ⟨s, hs, rfl⟩; rw [EReal.coe_le_coe_iff]
  rcases le_or_gt (F s₁) (F s) with hge | hlt
  · exact le_of_not_gt fun hgt ↦ (hmax ⟨hs, hge⟩ hgt.le).not_gt hgt
  · exact hlt.le.trans hs₀.2

/-- The extended action level of any $a \in \mathrm{Nov}_R(F)$ is strictly less than `⊤`. -/
theorem actionLevel_lt_top (a : NovikovModule R F) : actionLevel a < ⊤ := by
  by_cases ha : a = 0; · simp [ha]
  obtain ⟨s, -, hs⟩ := exists_mem_support_actionLevel_eq ha; exact hs ▸ EReal.coe_lt_top _

/-- No element of `NovikovModule R F` has extended action level equal to `⊤` ($+\infty$). -/
theorem actionLevel_ne_top (a : NovikovModule R F) : actionLevel a ≠ ⊤ :=
  (actionLevel_lt_top a).ne

/-- The extended action level of a nonzero point mass `single s r` is `(F s : EReal)`. -/
@[simp, grind =]
theorem actionLevel_single [DecidableEq S] (s : S) {r : R} (hr : r ≠ 0) :
    actionLevel (single s r : NovikovModule R F) = (F s : EReal) := by
  rw [actionLevel, single_val, Pi.support_single_of_ne hr, Set.image_singleton, sSup_singleton]

/-- Non-Archimedean triangle inequality $\ell_F(a + b) \le \max(\ell_F(a), \ell_F(b))$. -/
theorem actionLevel_add_le (a b : NovikovModule R F) :
    actionLevel (a + b) ≤ max (actionLevel a) (actionLevel b) := by
  rw [actionLevel, sSup_le_iff]
  rintro _ ⟨s, hs, rfl⟩
  rcases Function.support_add a.val b.val hs with hsa | hsb
  · exact (le_actionLevel_of_ne_zero hsa).trans (le_max_left _ _)
  · exact (le_actionLevel_of_ne_zero hsb).trans (le_max_right _ _)

/-- Ground-ring scalar multiplication does not increase the extended action level. -/
theorem actionLevel_smul_le (r : R) (a : NovikovModule R F) :
    actionLevel (r • a) ≤ actionLevel a := by
  rw [actionLevel, sSup_le_iff]
  rintro _ ⟨s, hs, rfl⟩
  exact le_actionLevel_of_ne_zero (right_ne_zero_of_mul hs)

/-- If $r \in R$ annihilates no nonzero coefficient of $a$, then $\ell_F(r \cdot a) = \ell_F(a)$. -/
theorem actionLevel_smul_eq_of_forall {r : R} {a : NovikovModule R F}
    (hr : ∀ s, a.val s ≠ 0 → r * a.val s ≠ 0) : actionLevel (r • a) = actionLevel a := by
  have hsupp : Function.support (r • a).val = Function.support a.val :=
    Set.ext fun s ↦ ⟨right_ne_zero_of_mul, hr s⟩
  rw [actionLevel, actionLevel, hsupp]

/-- Over a semiring without zero divisors, every nonzero scalar preserves `actionLevel`. -/
theorem actionLevel_smul_eq_of_nonZeroDivisor [NoZeroDivisors R] {r : R} (hr : r ≠ 0)
    (a : NovikovModule R F) : actionLevel (r • a) = actionLevel a :=
  actionLevel_smul_eq_of_forall fun _ hs ↦ mul_ne_zero hr hs

end ActionLevelSemiring

section ActionLevelRing

variable {R S : Type*} [Ring R] {F : S → ℝ}

/-- Negation preserves the extended action level: $\ell_F(-a) = \ell_F(a)$. -/
@[simp, grind =]
theorem actionLevel_neg (a : NovikovModule R F) : actionLevel (-a) = actionLevel a := by
  have hsupp : Function.support (-a).val = Function.support a.val := Function.support_neg a.val
  rw [actionLevel, actionLevel, hsupp]

/-- Non-Archimedean difference inequality $\ell_F(a - b) \le \max(\ell_F(a), \ell_F(b))$. -/
theorem actionLevel_sub_le (a b : NovikovModule R F) :
    actionLevel (a - b) ≤ max (actionLevel a) (actionLevel b) := by
  rw [sub_eq_add_neg, ← actionLevel_neg b]
  exact actionLevel_add_le a (-b)

private lemma actionLevel_add_eq_left_of_gt {a b : NovikovModule R F}
    (h : actionLevel b < actionLevel a) : actionLevel (a + b) = actionLevel a := by
  have ha : a ≠ 0 := by rintro rfl; exact not_lt_bot (actionLevel_zero (R := R) (F := F) ▸ h)
  obtain ⟨s₀, hs₀, hlev⟩ := exists_mem_support_actionLevel_eq ha
  have hbs₀ : b.val s₀ = 0 := eq_zero_of_actionLevel_lt (h.trans_eq hlev)
  have habs₀ : (a + b).val s₀ ≠ 0 := by simpa [hbs₀] using hs₀
  exact le_antisymm ((actionLevel_add_le a b).trans (max_eq_left h.le).le)
    (hlev ▸ le_actionLevel_of_ne_zero habs₀)

/-- Strict ultrametric equality: $\ell_F(a + b) = \max(\ell_F(a), \ell_F(b))$ when
$\ell_F(a) \neq \ell_F(b)$. -/
theorem actionLevel_add_eq_max_of_ne {a b : NovikovModule R F}
    (h : actionLevel a ≠ actionLevel b) :
    actionLevel (a + b) = max (actionLevel a) (actionLevel b) := by
  rcases h.lt_or_gt with hlt | hgt
  · rw [add_comm, max_comm, actionLevel_add_eq_left_of_gt hlt, max_eq_left hlt.le]
  · rw [actionLevel_add_eq_left_of_gt hgt, max_eq_left hgt.le]

end ActionLevelRing

section TorsorActionLevel

variable {R H ι : Type*} [Semiring R] [AddGroup H] [Finite ι] {P : ι → Type*}
  [∀ i, AddTorsor H (P i)] {N : H →+ ℝ} {F : (Σ i, P i) → ℝ}
  (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

include hF in
/-- On a finite disjoint union of $H$-torsors with equivariant potential
$F(i, h + p) = F(i, p) - N(h)$, Novikov scalar multiplication by any $\mu \in \mathrm{Nov}_R(H, N)$
satisfies $\ell_F(\mu \cdot a) \le \ell_F(a) - (\mathrm{ord}_N(\mu) : \overline{\mathbb{R}})$. -/
theorem actionLevel_novikovSMul_le (μ : NovikovSeries R H N) (a : NovikovModule R F) :
    let := module (R := R) hF
    actionLevel (μ • a) ≤ actionLevel a - (μ.order : EReal) := by
  intro
  let r : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  rw [actionLevel_def (μ • a), sSup_le_iff]
  rintro _ ⟨⟨i, p⟩, hp, rfl⟩
  have hcoord : (coordinates hF r (μ • a) i).coeff (p -ᵥ r i) ≠ 0 := by
    simpa [coordinates_coeff] using hp
  rw [coordinates_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  obtain ⟨g, k, hgk, hg, hk⟩ := NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hcoord
  have hg_ord : μ.order ≤ N g := NovikovSeries.order_le_of_coeff_ne_zero hg
  have hk_lev : (F ⟨i, k +ᵥ r i⟩ : EReal) ≤ actionLevel a :=
    le_actionLevel_of_ne_zero (by simpa [coordinates_coeff] using hk)
  have hp_eq : p = g +ᵥ (k +ᵥ r i) := by rw [← add_vadd, hgk, vsub_vadd]
  have hFp : F ⟨i, p⟩ ≤ F ⟨i, k +ᵥ r i⟩ - μ.order := by rw [hp_eq, hF]; linarith
  exact (EReal.coe_le_coe hFp).trans
    ((EReal.coe_sub _ _).le.trans (EReal.sub_le_sub hk_lev le_rfl))

end TorsorActionLevel

/-! ### Action sublevel submodules and level-shifting linear maps -/

section ActionSublevel

variable {R : Type*} [Ring R]

variable (R) in
/-- The action sublevel $R$-submodule $\mathcal{F}^{\le c}_R(F) \le \mathrm{Nov}_R(F)$ of completed
combinations vanishing on all generators of potential $> c$, upgrading `potentialFiltration`. -/
def actionSublevel {S : Type*} (F : S → ℝ) (c : ℝ) :
    Submodule R (NovikovModule R F) where
  toAddSubmonoid := (potentialFiltration R F c).toAddSubmonoid
  smul_mem' r _ ha := smul_mem_potentialFiltration r ha

/-- Definitional characterization of `actionSublevel`. -/
theorem actionSublevel_def {S : Type*} (F : S → ℝ) (c : ℝ) :
    actionSublevel R F c =
      { toAddSubmonoid := (potentialFiltration R F c).toAddSubmonoid
        smul_mem' := fun r _ ha ↦ smul_mem_potentialFiltration r ha } := rfl

/-- Membership in `actionSublevel R F c` coincides with membership in `potentialFiltration R F c`.
-/
theorem mem_actionSublevel_iff_mem_potentialFiltration {S : Type*} {F : S → ℝ}
    {c : ℝ} {a : NovikovModule R F} :
    a ∈ actionSublevel R F c ↔ a ∈ potentialFiltration R F c := Iff.rfl

/-- Membership criterion for `actionSublevel R F c`. -/
@[simp, grind =]
theorem mem_actionSublevel {S : Type*} {F : S → ℝ} {c : ℝ} {a : NovikovModule R F} :
    a ∈ actionSublevel R F c ↔ ∀ s, c < F s → a.val s = 0 :=
  mem_actionSublevel_iff_mem_potentialFiltration.trans mem_potentialFiltration

/-- The underlying set of `actionSublevel R F c` equals that of `potentialFiltration R F c`. -/
@[simp, grind =]
theorem coe_actionSublevel_eq_potentialFiltration {S : Type*} (F : S → ℝ) (c : ℝ) :
    (actionSublevel R F c : Set (NovikovModule R F)) =
      (potentialFiltration R F c : Set (NovikovModule R F)) := rfl

/-- The sublevel submodules $\mathcal{F}^{\le c}_R(F)$ increase monotonically with $c$. -/
theorem monotone_actionSublevel {S : Type*} {F : S → ℝ} : Monotone (actionSublevel R F) :=
  fun _ _ h ↦ monotone_potentialFiltration h

/-- Membership in $\mathcal{F}^{\le c}_R(F)$ is equivalent to $\ell_F(a) \le (c : EReal)$. -/
theorem actionLevel_le_coe_iff {S : Type*} {F : S → ℝ} {c : ℝ} {a : NovikovModule R F} :
    actionLevel a ≤ (c : EReal) ↔ a ∈ actionSublevel R F c := by
  rw [actionLevel, sSup_le_iff, mem_actionSublevel]
  refine ⟨fun h s hcs ↦ by_contra fun hsa ↦
    (EReal.coe_lt_coe_iff.mpr hcs).not_ge (h _ ⟨s, hsa, rfl⟩), ?_⟩
  rintro h _ ⟨s, hsa, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (not_lt.mp fun hcs ↦ hsa (h s hcs))

/-- An $R$-linear map $f \colon \mathrm{Nov}_R(F_1) \to \mathrm{Nov}_R(F_2)$ shifts action by at
most $C \in \mathbb{R}$ if $f(\mathcal{F}^{\le c}_R(F_1)) \subseteq
\mathcal{F}^{\le c + C}_R(F_2)$ for all $c \in \mathbb{R}$. -/
def ShiftsActionBy {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (C : ℝ) : Prop :=
  ∀ c : ℝ, ∀ a ∈ actionSublevel R F₁ c, f a ∈ actionSublevel R F₂ (c + C)

/-- Definitional characterization of `ShiftsActionBy`. -/
@[simp, grind =]
theorem shiftsActionBy_iff {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂} {C : ℝ} :
    ShiftsActionBy f C ↔
      ∀ c : ℝ, ∀ a ∈ actionSublevel R F₁ c, f a ∈ actionSublevel R F₂ (c + C) := Iff.rfl

/-- An $R$-linear endomorphism $d$ preserves the action filtration if
$d(\mathcal{F}^{\le c}_R(F)) \subseteq \mathcal{F}^{\le c}_R(F)$ for all $c \in \mathbb{R}$. -/
def PreservesActionFiltration {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) : Prop :=
  ∀ c : ℝ, ∀ a ∈ actionSublevel R F c, d a ∈ actionSublevel R F c

/-- Definitional characterization of `PreservesActionFiltration`. -/
@[simp, grind =]
theorem preservesActionFiltration_iff {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} :
    PreservesActionFiltration d ↔
      ∀ c : ℝ, ∀ a ∈ actionSublevel R F c, d a ∈ actionSublevel R F c := Iff.rfl

/-- Preserving the action filtration is equivalent to shifting action by at most `0`. -/
theorem preservesActionFiltration_iff_shiftsActionBy_zero {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} :
    PreservesActionFiltration d ↔ ShiftsActionBy d 0 := by
  simp [PreservesActionFiltration, ShiftsActionBy]

/-- Upward monotonicity of `ShiftsActionBy` in the action-shift bound $C \le C'$. -/
theorem ShiftsActionBy.mono {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂} {C C' : ℝ}
    (hf : ShiftsActionBy f C) (hCC' : C ≤ C') : ShiftsActionBy f C' :=
  fun c a ha ↦ monotone_actionSublevel (add_le_add_right hCC' c) (hf c a ha)

/-- Every linear map shifting action by a finite bound $C$ is continuous in the potential-cutoff
topology. -/
theorem ShiftsActionBy.continuous {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂} {C : ℝ} (hf : ShiftsActionBy f C) :
    Continuous f := continuous_of_mem_potentialFiltration_add hf

/-- Every filtration-preserving linear endomorphism is continuous in the potential-cutoff topology.
-/
theorem PreservesActionFiltration.continuous {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : PreservesActionFiltration d) :
    Continuous d := (preservesActionFiltration_iff_shiftsActionBy_zero.mp hd).continuous

/-- An $R$-linear map $f \colon \mathrm{Nov}_R(F_1) \to \mathrm{Nov}_R(F_0)$ shifts action by at
most $C \in \mathbb{R}$ iff $\ell_{F_0}(f(a)) \le \ell_{F_1}(a) + (C : \overline{\mathbb{R}})$. -/
theorem shiftsActionBy_iff_actionLevel_le {S₁ S₀ : Type*} {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ} :
    ShiftsActionBy f C ↔ ∀ a, actionLevel (f a) ≤ actionLevel a + (C : EReal) := by
  constructor
  · intro hf a
    by_cases ha : a = 0
    · simp [ha]
    · obtain ⟨s₀, -, hlev⟩ := exists_mem_support_actionLevel_eq ha
      have hfa := hf (F₁ s₀) a (actionLevel_le_coe_iff.mp hlev.le)
      rw [hlev, ← EReal.coe_add]
      exact actionLevel_le_coe_iff.mpr hfa
  · intro hf c a ha
    apply actionLevel_le_coe_iff.mp
    rw [EReal.coe_add]
    exact (hf a).trans (add_le_add (actionLevel_le_coe_iff.mpr ha) le_rfl)

/-- Every supported kernel map `kernelMap hm hmfin` with potential bound $F_0(p_0) \le F_1(p_1) + C$
shifts action by at most $C$. -/
theorem shiftsActionBy_kernelMap {S₁ S₀ : Type*} {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ} {C : ℝ}
    {m : S₁ → S₀ → R} (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
    (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀) : ShiftsActionBy (kernelMap hm hmfin) C :=
  fun _ _ ha ↦ kernelMap_mem_potentialFiltration hm hmfin ha

/-- Action-level bound $\ell_{F_0}(\mathrm{kernelMap}(m)(a)) \le \ell_{F_1}(a) + C$. -/
theorem actionLevel_kernelMap_le {S₁ S₀ : Type*} {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ} {C : ℝ}
    {m : S₁ → S₀ → R} (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
    (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀) (a : NovikovModule R F₁) :
    actionLevel (kernelMap hm hmfin a) ≤ actionLevel a + (C : EReal) :=
  shiftsActionBy_iff_actionLevel_le.mp (shiftsActionBy_kernelMap hm hmfin) a

end ActionSublevel

section KernelProductLevel

variable {R S₁ S₂ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {C : ℝ} {n : S₁ → S₂ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)

include hn hfin

/-- Supported product kernels map $\mathcal{F}^{\le c_1} \times \mathcal{F}^{\le c_2}$ into
$\mathcal{F}^{\le c_1 + c_2 + C}$. -/
theorem kernelProduct_mem_actionSublevel {c₁ c₂ : ℝ} {a : NovikovModule R F₁}
    {b : NovikovModule R F₂} (ha : a ∈ actionSublevel R F₁ c₁) (hb : b ∈ actionSublevel R F₂ c₂) :
    kernelProduct hn hfin a b ∈ actionSublevel R F₀ (c₁ + c₂ + C) :=
  kernelProduct_mem_potentialFiltration hn hfin ha hb

/-- Supported product kernels satisfy
$\ell_{F_0}(a \star_n b) \le \ell_{F_1}(a) + \ell_{F_2}(b) + (C : \overline{\mathbb{R}})$. -/
theorem actionLevel_kernelProduct_le (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    actionLevel (kernelProduct hn hfin a b) ≤ actionLevel a + actionLevel b + (C : EReal) := by
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [hb]
  obtain ⟨s₁, -, hlev₁⟩ := exists_mem_support_actionLevel_eq ha
  obtain ⟨s₂, -, hlev₂⟩ := exists_mem_support_actionLevel_eq hb
  have hprod := kernelProduct_mem_actionSublevel hn hfin
    (actionLevel_le_coe_iff.mp hlev₁.le) (actionLevel_le_coe_iff.mp hlev₂.le)
  rw [hlev₁, hlev₂, ← EReal.coe_add, ← EReal.coe_add]
  exact actionLevel_le_coe_iff.mpr hprod

end KernelProductLevel

/-! ### Sublevel cycles, boundaries, filtered Floer homology, and persistence maps -/

section FilteredHomology

variable {R : Type*} [Ring R]

/-- The sublevel cycles submodule $Z^{\le c}(d, F) = \ker(d) \cap \mathcal{F}^{\le c}_R(F)$. -/
def sublevelCycles {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) : Submodule R (NovikovModule R F) :=
  LinearMap.ker d ⊓ actionSublevel R F c

/-- Definitional characterization of `sublevelCycles`. -/
theorem sublevelCycles_def {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    sublevelCycles d c = LinearMap.ker d ⊓ actionSublevel R F c := rfl

/-- Membership criterion for `sublevelCycles d c`. -/
@[simp, grind =]
theorem mem_sublevelCycles {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {c : ℝ} {z : NovikovModule R F} :
    z ∈ sublevelCycles d c ↔ d z = 0 ∧ z ∈ actionSublevel R F c := Iff.rfl

/-- Sublevel cycle submodules $Z^{\le c}(d, F)$ increase monotonically with $c$. -/
theorem monotone_sublevelCycles {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) : Monotone (sublevelCycles d) :=
  fun _ _ hcc' ↦ inf_le_inf_left _ (monotone_actionSublevel hcc')

/-- The sublevel boundaries submodule $B^{\le c}(d, F) = d(\mathcal{F}^{\le c}_R(F))$. -/
def sublevelBoundaries {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) : Submodule R (NovikovModule R F) :=
  (actionSublevel R F c).map d

/-- Definitional characterization of `sublevelBoundaries`. -/
theorem sublevelBoundaries_def {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    sublevelBoundaries d c = (actionSublevel R F c).map d := rfl

/-- Membership criterion for `sublevelBoundaries d c`. -/
@[simp, grind =]
theorem mem_sublevelBoundaries {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {c : ℝ} {b : NovikovModule R F} :
    b ∈ sublevelBoundaries d c ↔ ∃ x ∈ actionSublevel R F c, d x = b := Submodule.mem_map

/-- Every sublevel boundary is a sublevel cycle when $d \circ d = 0$ and $d$ preserves the
filtration. -/
theorem sublevelBoundaries_le_sublevelCycles {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0)
    (hfilt : PreservesActionFiltration d) (c : ℝ) :
    sublevelBoundaries d c ≤ sublevelCycles d c := by
  rintro b ⟨x, hx, rfl⟩
  exact ⟨LinearMap.mem_ker.mpr (by simpa using congr($hd x)), hfilt c x hx⟩

/-- The sublevel boundaries pulled back inside `sublevelCycles d c`. -/
def sublevelBoundariesInCycles {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) : Submodule R (sublevelCycles d c) :=
  (sublevelBoundaries d c).comap (sublevelCycles d c).subtype

/-- Definitional characterization of `sublevelBoundariesInCycles`. -/
theorem sublevelBoundariesInCycles_def {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    sublevelBoundariesInCycles d c =
      (sublevelBoundaries d c).comap (sublevelCycles d c).subtype := rfl

/-- Membership criterion for `sublevelBoundariesInCycles d c`. -/
@[simp, grind =]
theorem mem_sublevelBoundariesInCycles {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {c : ℝ} {z : sublevelCycles d c} :
    z ∈ sublevelBoundariesInCycles d c ↔ (z : NovikovModule R F) ∈ sublevelBoundaries d c := Iff.rfl

/-- Filtered Floer homology $\mathrm{HF}^{\le c}(d, F) = Z^{\le c}(d, F) / B^{\le c}(d, F)$. -/
abbrev FilteredHomology {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) : Type _ :=
  sublevelCycles d c ⧸ sublevelBoundariesInCycles d c

/-- The canonical quotient projection $Z^{\le c}(d, F) \to \mathrm{HF}^{\le c}(d, F)$. -/
def filteredHomologyMk {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    sublevelCycles d c →ₗ[R] FilteredHomology d c := (sublevelBoundariesInCycles d c).mkQ

/-- Definitional characterization of `filteredHomologyMk`. -/
theorem filteredHomologyMk_def {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    filteredHomologyMk d c = (sublevelBoundariesInCycles d c).mkQ := rfl

/-- Evaluation of `filteredHomologyMk d c` on a sublevel cycle. -/
@[simp, grind =]
theorem filteredHomologyMk_apply {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) (z : sublevelCycles d c) :
    filteredHomologyMk d c z = Submodule.Quotient.mk z := rfl

/-- Every filtered homology class in `FilteredHomology d c` is represented by a sublevel cycle. -/
theorem filteredHomologyMk_surjective {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    Function.Surjective (filteredHomologyMk d c) := Submodule.mkQ_surjective _

/-- A sublevel cycle vanishes in `FilteredHomology d c` if and only if it is a sublevel boundary.
-/
theorem filteredHomologyMk_eq_zero_iff {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) (z : sublevelCycles d c) :
    filteredHomologyMk d c z = 0 ↔ (z : NovikovModule R F) ∈ sublevelBoundaries d c :=
  Submodule.Quotient.mk_eq_zero _

/-- The persistence homomorphism $\iota_{c, c'} \colon \mathrm{HF}^{\le c}(d, F) \to
\mathrm{HF}^{\le c'}(d, F)$ for $c \le c'$. -/
def filteredPersistenceMap {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) {c c' : ℝ} (hcc' : c ≤ c') :
    FilteredHomology d c →ₗ[R] FilteredHomology d c' :=
  (sublevelBoundariesInCycles d c).mapQ (sublevelBoundariesInCycles d c')
    (Submodule.inclusion (monotone_sublevelCycles d hcc'))
    (fun _ hz ↦ by
      obtain ⟨x, hx, hdx⟩ := mem_sublevelBoundaries.mp hz
      exact mem_sublevelBoundaries.mpr ⟨x, monotone_actionSublevel hcc' hx, hdx⟩)

/-- Evaluation of `filteredPersistenceMap` on the quotient class of a sublevel cycle. -/
@[simp, grind =]
theorem filteredPersistenceMap_mk {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) {c c' : ℝ} (hcc' : c ≤ c')
    (z : sublevelCycles d c) :
    filteredPersistenceMap d hcc' (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z : NovikovModule R F), monotone_sublevelCycles d hcc' z.2⟩ := rfl

/-- The persistence map $\iota_{c, c}$ is the identity. -/
@[simp, grind =]
theorem filteredPersistenceMap_refl {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (c : ℝ) :
    filteredPersistenceMap d (le_refl c) = LinearMap.id := by ext z; simp

/-- Functoriality $\iota_{c_2, c_3} \circ \iota_{c_1, c_2} = \iota_{c_1, c_3}$ of persistence maps.
-/
theorem filteredPersistenceMap_trans {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    {c₁ c₂ c₃ : ℝ} (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) :
    (filteredPersistenceMap d h₂₃).comp (filteredPersistenceMap d h₁₂) =
      filteredPersistenceMap d (h₁₂.trans h₂₃) := by ext z; simp

/-- The canonical map $\iota_c \colon \mathrm{HF}^{\le c}(d, F) \to H(d) = \ker(d) / \mathrm{im}(d)$
into total homology (`LinearMap.homology`). -/
def filteredToHomology {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) (c : ℝ) :
    FilteredHomology d c →ₗ[R] d.homology hd :=
  (sublevelBoundariesInCycles d c).mapQ d.boundariesInKer (Submodule.inclusion inf_le_left)
    (fun _ hz ↦ by obtain ⟨x, -, hdx⟩ := mem_sublevelBoundaries.mp hz; exact ⟨x, hdx⟩)

/-- Evaluation of `filteredToHomology` on the quotient class of a sublevel cycle. -/
@[simp, grind =]
theorem filteredToHomology_mk {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) (c : ℝ)
    (z : sublevelCycles d c) :
    filteredToHomology hd c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z : NovikovModule R F), z.2.1⟩ := rfl

/-- Compatibility $\iota_{c'} \circ \iota_{c, c'} = \iota_c$ with the maps to total homology. -/
@[simp, grind =]
theorem filteredToHomology_comp_filteredPersistenceMap {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    (hd : d ∘ₗ d = 0) {c c' : ℝ} (hcc' : c ≤ c') :
    (filteredToHomology hd c').comp (filteredPersistenceMap d hcc') =
      filteredToHomology hd c := by ext z; simp

/-- Every total homology class lies in the range of `filteredToHomology hd c` for some $c$. -/
theorem exists_mem_range_filteredToHomology {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) (α : d.homology hd) :
    ∃ c : ℝ, α ∈ LinearMap.range (filteredToHomology hd c) := by
  obtain ⟨z, rfl⟩ := d.homologyπ_surjective hd α
  obtain ⟨c, hc⟩ := exists_mem_potentialFiltration (z : NovikovModule R F)
  exact ⟨c, filteredHomologyMk d c ⟨z, ⟨z.2, hc⟩⟩, by simp⟩

/-- The $R$-linear map $\Phi_c \colon \mathrm{HF}^{\le c}(d_1, F_1) \to
\mathrm{HF}^{\le c + C}(d_2, F_2)$ induced by a chain map $\Phi$ ($d_2 \circ \Phi = \Phi \circ d_1$)
shifting action by at most $C$. -/
def filteredHomologyMap {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (hcomm : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) {C : ℝ} (hΦ : ShiftsActionBy Φ C) (c : ℝ) :
    FilteredHomology d₁ c →ₗ[R] FilteredHomology d₂ (c + C) :=
  (sublevelBoundariesInCycles d₁ c).mapQ (sublevelBoundariesInCycles d₂ (c + C))
    (Φ.restrict (p := sublevelCycles d₁ c) (q := sublevelCycles d₂ (c + C)) fun z hz ↦
      ⟨LinearMap.mem_ker.mpr <| by
        have hdz : d₂ (Φ z) = Φ (d₁ z) := congr($hcomm z)
        rw [hdz, LinearMap.mem_ker.mp hz.1, map_zero],
       hΦ c z hz.2⟩)
    (fun _ hz ↦ by
      obtain ⟨x, hx, hdx⟩ := mem_sublevelBoundaries.mp hz
      refine mem_sublevelBoundaries.mpr ⟨Φ x, hΦ c x hx, ?_⟩
      have hcommx : d₂ (Φ x) = Φ (d₁ x) := congr($hcomm x)
      rw [hcommx, hdx]; rfl)

/-- Evaluation of `filteredHomologyMap` on the quotient class of a sublevel cycle. -/
@[simp, grind =]
theorem filteredHomologyMap_mk {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (hcomm : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) {C : ℝ} (hΦ : ShiftsActionBy Φ C) (c : ℝ)
    (z : sublevelCycles d₁ c) :
    filteredHomologyMap Φ hcomm hΦ c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Φ z, ⟨LinearMap.mem_ker.mpr <| by
        have hdz : d₂ (Φ z) = Φ (d₁ z) := congr($hcomm z)
        rw [hdz, LinearMap.mem_ker.mp z.2.1, map_zero], hΦ c z z.2.2⟩⟩ := rfl

/-- Total-homology naturality $\iota_{c + C} \circ \Phi_c = \Phi_* \circ \iota_c$. -/
theorem filteredToHomology_comp_filteredHomologyMap {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0) (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (hcomm : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) {C : ℝ} (hΦ : ShiftsActionBy Φ C) (c : ℝ) :
    (filteredToHomology hd₂ (c + C)).comp (filteredHomologyMap Φ hcomm hΦ c) =
      (LinearMap.homologyMap Φ hd₁ hd₂ hcomm.symm).comp (filteredToHomology hd₁ c) := by
  ext z; simp

/-- Naturality of `filteredHomologyMap` with respect to `filteredPersistenceMap`. -/
theorem filteredHomologyMap_comp_filteredPersistenceMap {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (hcomm : d₂ ∘ₗ Φ = Φ ∘ₗ d₁)
    {C : ℝ} (hΦ : ShiftsActionBy Φ C) {c c' : ℝ} (hcc' : c ≤ c') :
    (filteredHomologyMap Φ hcomm hΦ c').comp (filteredPersistenceMap d₁ hcc') =
      (filteredPersistenceMap d₂ (add_le_add_left hcc' C)).comp
        (filteredHomologyMap Φ hcomm hΦ c) := by ext z; simp

/-- Filtered continuation interleaving: if chain maps $\Phi$ and $\Psi$ shift action by $C_1$ and
$C_2$ with $C_1 + C_2 \ge 0$, and $K_1$ shifts action by $C_1 + C_2$ with
$\Psi \circ \Phi - \mathrm{id} = d_1 \circ K_1 + K_1 \circ d_1$, then
$\Psi_{c + C_1} \circ \Phi_c = \iota_{c, c + C_1 + C_2}$ on $\mathrm{HF}^{\le c}(d_1, F_1)$. -/
theorem filteredHomologyMap_comp_eq_filteredPersistenceMap
    {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁)
    (K₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁)
    (hcomm₁ : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) (hcomm₂ : d₁ ∘ₗ Ψ = Ψ ∘ₗ d₂)
    {C₁ C₂ : ℝ} (hΦ : ShiftsActionBy Φ C₁) (hΨ : ShiftsActionBy Ψ C₂)
    (hC : 0 ≤ C₁ + C₂) (hK₁ : ShiftsActionBy K₁ (C₁ + C₂))
    (hhom : Ψ ∘ₗ Φ - LinearMap.id = d₁ ∘ₗ K₁ + K₁ ∘ₗ d₁) (c : ℝ) :
    (filteredHomologyMap Ψ hcomm₂ hΨ (c + C₁)).comp (filteredHomologyMap Φ hcomm₁ hΦ c) =
      filteredPersistenceMap d₁ (by linarith : c ≤ c + C₁ + C₂) := by
  refine LinearMap.ext fun α ↦ ?_
  obtain ⟨z, rfl⟩ := filteredHomologyMk_surjective d₁ c α
  change filteredHomologyMap Ψ hcomm₂ hΨ (c + C₁)
      (filteredHomologyMap Φ hcomm₁ hΦ c (Submodule.Quotient.mk z)) =
    filteredPersistenceMap d₁ (by linarith : c ≤ c + C₁ + C₂) (Submodule.Quotient.mk z)
  rw [filteredHomologyMap_mk, filteredHomologyMap_mk, filteredPersistenceMap_mk,
    Submodule.Quotient.eq, mem_sublevelBoundariesInCycles, mem_sublevelBoundaries]
  refine ⟨K₁ z, monotone_actionSublevel (by linarith) (hK₁ c z z.2.2), ?_⟩
  have hhomz : Ψ (Φ z) - z = d₁ (K₁ z) + K₁ (d₁ z) := congr($hhom z)
  rw [LinearMap.mem_ker.mp z.2.1, map_zero, add_zero] at hhomz
  exact hhomz.symm

end FilteredHomology

/-! ### Usher boundary depth, stability, and topological closedness of boundaries -/

section BoundaryDepth

variable {R : Type*} [Ring R]

/-- A real number $\delta \ge 0$ is a uniform boundary-depth bound for $(d, F)$ if for every
$c \in \mathbb{R}$, $\mathrm{im}(d) \cap \mathcal{F}^{\le c}_R(F) \subseteq
d(\mathcal{F}^{\le c + \delta}_R(F))$. -/
def HasBoundaryDepthBound {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ c : ℝ, ∀ b ∈ LinearMap.range d, b ∈ actionSublevel R F c →
    ∃ x ∈ actionSublevel R F (c + δ), d x = b

/-- Definitional characterization of `HasBoundaryDepthBound`. -/
@[simp, grind =]
theorem hasBoundaryDepthBound_iff {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {δ : ℝ} :
    HasBoundaryDepthBound d δ ↔
      0 ≤ δ ∧ ∀ c : ℝ, ∀ b ∈ LinearMap.range d, b ∈ actionSublevel R F c →
        ∃ x ∈ actionSublevel R F (c + δ), d x = b := Iff.rfl

/-- Upward monotonicity of `HasBoundaryDepthBound` in the bound $\delta \le \delta'$. -/
theorem HasBoundaryDepthBound.mono {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {δ δ' : ℝ}
    (h : HasBoundaryDepthBound d δ) (hδ : δ ≤ δ') : HasBoundaryDepthBound d δ' :=
  ⟨h.1.trans hδ, fun c b hb hbc ↦ by
    obtain ⟨x, hx, hdx⟩ := h.2 c b hb hbc
    exact ⟨x, monotone_actionSublevel (add_le_add_right hδ c) hx, hdx⟩⟩

/-- Every nonnegative $\delta \ge 0$ is a uniform boundary-depth bound for the zero differential.
-/
theorem hasBoundaryDepthBound_zero_map {S : Type*} {F : S → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    HasBoundaryDepthBound (0 : NovikovModule R F →ₗ[R] NovikovModule R F) δ :=
  ⟨hδ, fun _ b hb _ ↦ by obtain ⟨w, rfl⟩ := hb; exact ⟨0, zero_mem _, rfl⟩⟩

/-- Equivalence between uniform boundary-depth bounds $\delta \ge 0$ and persistence-kernel
containment $\ker(\iota_c) \le \ker(\iota_{c, c + \delta})$ across all $c \in \mathbb{R}$. -/
theorem hasBoundaryDepthBound_iff_ker_filteredToHomology_le {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    (hd : d ∘ₗ d = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasBoundaryDepthBound d δ ↔
      ∀ c : ℝ, LinearMap.ker (filteredToHomology hd c) ≤
        LinearMap.ker (filteredPersistenceMap d (by linarith : c ≤ c + δ)) := by
  constructor
  · intro h c α hα
    obtain ⟨z, rfl⟩ := filteredHomologyMk_surjective d c α
    rw [filteredHomologyMk_apply, LinearMap.mem_ker, filteredToHomology_mk,
      Submodule.Quotient.mk_eq_zero, d.mem_boundariesInKer] at hα
    obtain ⟨x, hx, hdx⟩ := h.2 c z hα z.2.2
    rw [filteredHomologyMk_apply, LinearMap.mem_ker, filteredPersistenceMap_mk,
      Submodule.Quotient.mk_eq_zero, mem_sublevelBoundariesInCycles, mem_sublevelBoundaries]
    exact ⟨x, hx, hdx⟩
  · intro h
    refine ⟨hδ, fun c b hb hbc ↦ ?_⟩
    obtain ⟨w, rfl⟩ := hb
    let z : sublevelCycles d c :=
      ⟨d w, ⟨LinearMap.mem_ker.mpr (by simpa using congr($hd w)), hbc⟩⟩
    have hz_ker : filteredHomologyMk d c z ∈ LinearMap.ker (filteredToHomology hd c) := by
      rw [LinearMap.mem_ker, filteredHomologyMk_apply, filteredToHomology_mk,
        Submodule.Quotient.mk_eq_zero, d.mem_boundariesInKer]
      exact ⟨w, rfl⟩
    have hz_pers := h c hz_ker
    rwa [LinearMap.mem_ker, filteredHomologyMk_apply, filteredPersistenceMap_mk,
      Submodule.Quotient.mk_eq_zero, mem_sublevelBoundariesInCycles, mem_sublevelBoundaries]
      at hz_pers

/-- Usher's boundary depth $\beta(d, F) \in [0, +\infty]$ (`ℝ≥0∞`), defined as the infimum of
`ENNReal.ofReal δ` over all uniform boundary-depth bounds $\delta \ge 0$. -/
def boundaryDepth {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ δ : ℝ, HasBoundaryDepthBound d δ ∧ x = ENNReal.ofReal δ}

/-- Definitional characterization of `boundaryDepth`. -/
theorem boundaryDepth_def {S : Type*} {F : S → ℝ}
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) :
    boundaryDepth d =
      sInf {x : ℝ≥0∞ | ∃ δ : ℝ, HasBoundaryDepthBound d δ ∧ x = ENNReal.ofReal δ} := rfl

/-- Every uniform boundary-depth bound $\delta$ upper-bounds `boundaryDepth d`. -/
theorem boundaryDepth_le_of_hasBoundaryDepthBound {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {δ : ℝ}
    (h : HasBoundaryDepthBound d δ) : boundaryDepth d ≤ ENNReal.ofReal δ :=
  sInf_le ⟨δ, h, rfl⟩

/-- Every real $\delta$ with $\beta(d, F) < \mathrm{ofReal}(\delta)$ is a uniform boundary-depth
bound for $d$. -/
theorem hasBoundaryDepthBound_of_boundaryDepth_lt {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {δ : ℝ}
    (h : boundaryDepth d < ENNReal.ofReal δ) : HasBoundaryDepthBound d δ := by
  have hpos : 0 < δ := ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  obtain ⟨_, ⟨δ₀, hδ₀, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact hδ₀.mono ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt).le

/-- Boundary depth is finite if and only if $d$ admits some finite uniform boundary-depth bound. -/
theorem boundaryDepth_lt_top_iff {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} :
    boundaryDepth d < ⊤ ↔ ∃ δ : ℝ, HasBoundaryDepthBound d δ := by
  rw [boundaryDepth_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨δ, hδ, rfl⟩, _⟩ ↦ ⟨δ, hδ⟩,
    fun ⟨δ, hδ⟩ ↦ ⟨ENNReal.ofReal δ, ⟨δ, hδ, rfl⟩, ENNReal.ofReal_lt_top⟩⟩

/-- The boundary depth of the zero differential is `0`. -/
@[simp, grind =]
theorem boundaryDepth_zero {S : Type*} {F : S → ℝ} :
    boundaryDepth (0 : NovikovModule R F →ₗ[R] NovikovModule R F) = 0 :=
  le_antisymm (by simpa using
    boundaryDepth_le_of_hasBoundaryDepthBound (hasBoundaryDepthBound_zero_map le_rfl)) zero_le

/-- Usher's boundary-depth bound transfer under a shifted chain homotopy
$\Phi \circ \Psi - \mathrm{id} = d_2 \circ K_2 + K_2 \circ d_2$. -/
theorem hasBoundaryDepthBound_of_shifted_homotopy {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂} (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁)
    (K₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂)
    (hcomm₁ : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) (hcomm₂ : d₁ ∘ₗ Ψ = Ψ ∘ₗ d₂)
    {C₁ C₂ : ℝ} (hΦ : ShiftsActionBy Φ C₁) (hΨ : ShiftsActionBy Ψ C₂)
    (hC : 0 ≤ C₁ + C₂) (hK₂ : ShiftsActionBy K₂ (C₁ + C₂))
    (hhom₂ : Φ ∘ₗ Ψ - LinearMap.id = d₂ ∘ₗ K₂ + K₂ ∘ₗ d₂)
    {δ : ℝ} (hδ : HasBoundaryDepthBound d₁ δ) : HasBoundaryDepthBound d₂ (δ + (C₁ + C₂)) := by
  refine ⟨add_nonneg hδ.1 hC, fun c y hy hyc ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hy
  obtain ⟨x, hx, hdx⟩ :=
    hδ.2 (c + C₂) (Ψ (d₂ w)) ⟨Ψ w, congr($hcomm₂ w)⟩ (hΨ c (d₂ w) hyc)
  have hd₂y : d₂ (d₂ w) = 0 := by simpa using congr($hd₂ w)
  have hhom_y : Φ (Ψ (d₂ w)) - d₂ w = d₂ (K₂ (d₂ w)) + K₂ (d₂ (d₂ w)) := congr($hhom₂ (d₂ w))
  rw [hd₂y, map_zero, add_zero] at hhom_y
  refine ⟨Φ x - K₂ (d₂ w), sub_mem ?_ ?_, ?_⟩
  · exact monotone_actionSublevel (by linarith) (hΦ (c + C₂ + δ) x hx)
  · exact monotone_actionSublevel (by linarith [hδ.1]) (hK₂ c (d₂ w) hyc)
  · have hd₂Φx : d₂ (Φ x) = Φ (d₁ x) := congr($hcomm₁ x)
    rw [map_sub, hd₂Φx, hdx, sub_eq_iff_eq_add]
    exact sub_eq_iff_eq_add'.mp hhom_y

/-- Usher's quantitative boundary-depth inequality
$\beta(d_2, F_2) \le \beta(d_1, F_1) + \mathrm{ofReal}(C_1 + C_2)$. -/
theorem boundaryDepth_le_add_of_shifted_homotopy {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂} (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁)
    (K₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂)
    (hcomm₁ : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) (hcomm₂ : d₁ ∘ₗ Ψ = Ψ ∘ₗ d₂)
    {C₁ C₂ : ℝ} (hΦ : ShiftsActionBy Φ C₁) (hΨ : ShiftsActionBy Ψ C₂)
    (hC : 0 ≤ C₁ + C₂) (hK₂ : ShiftsActionBy K₂ (C₁ + C₂))
    (hhom₂ : Φ ∘ₗ Ψ - LinearMap.id = d₂ ∘ₗ K₂ + K₂ ∘ₗ d₂) :
    boundaryDepth d₂ ≤ boundaryDepth d₁ + ENNReal.ofReal (C₁ + C₂) := by
  rw [← tsub_le_iff_right, boundaryDepth_def d₁, le_sInf_iff]
  rintro _ ⟨δ, hδ, rfl⟩
  have h2 := boundaryDepth_le_of_hasBoundaryDepthBound
    (hasBoundaryDepthBound_of_shifted_homotopy hd₂ Φ Ψ K₂ hcomm₁ hcomm₂ hΦ hΨ hC hK₂ hhom₂ hδ)
  rw [ENNReal.ofReal_add hδ.1 hC] at h2
  exact tsub_le_iff_right.mpr h2

/-- Symmetric Usher boundary-depth inequality
$\beta(d_1, F_1) \le \beta(d_2, F_2) + \mathrm{ofReal}(C_1 + C_2)$. -/
theorem boundaryDepth_le_add_of_shifted_homotopy_symm {S₁ S₂ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
    {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
    {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂} (hd₁ : d₁ ∘ₗ d₁ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁)
    (K₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁)
    (hcomm₁ : d₂ ∘ₗ Φ = Φ ∘ₗ d₁) (hcomm₂ : d₁ ∘ₗ Ψ = Ψ ∘ₗ d₂)
    {C₁ C₂ : ℝ} (hΦ : ShiftsActionBy Φ C₁) (hΨ : ShiftsActionBy Ψ C₂)
    (hC : 0 ≤ C₁ + C₂) (hK₁ : ShiftsActionBy K₁ (C₁ + C₂))
    (hhom₁ : Ψ ∘ₗ Φ - LinearMap.id = d₁ ∘ₗ K₁ + K₁ ∘ₗ d₁) :
    boundaryDepth d₁ ≤ boundaryDepth d₂ + ENNReal.ofReal (C₁ + C₂) := by
  rw [add_comm C₁ C₂]
  exact boundaryDepth_le_add_of_shifted_homotopy hd₁ Ψ Φ K₁ hcomm₂ hcomm₁ hΨ hΦ
    (add_comm C₁ C₂ ▸ hC) (add_comm C₁ C₂ ▸ hK₁) hhom₁

/-- Filtration-approximation completeness of boundaries: if $d$ preserves the action filtration and
admits a finite uniform boundary-depth bound $\delta \ge 0$, then any $z \in \mathrm{Nov}_R(F)$
approximated modulo $\mathcal{F}^{\le C}_R(F)$ by elements of $\mathrm{im}(d)$ for every
$C \in \mathbb{R}$ belongs to $\mathrm{im}(d)$. -/
theorem mem_range_of_approx_of_hasBoundaryDepthBound {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    (hfilt : PreservesActionFiltration d) {δ : ℝ} (hδ : HasBoundaryDepthBound d δ)
    {z : NovikovModule R F}
    (hz : ∀ C : ℝ, ∃ b ∈ LinearMap.range d, z - b ∈ actionSublevel R F C) :
    z ∈ LinearMap.range d := by
  choose b hb_range hzb using fun k : ℕ ↦ hz (-(k : ℝ))
  obtain ⟨x₀, hx₀⟩ := hb_range 0
  have hdiff_range (k : ℕ) : b (k + 1) - b k ∈ LinearMap.range d :=
    sub_mem (hb_range (k + 1)) (hb_range k)
  have hdiff_sub (k : ℕ) : b (k + 1) - b k ∈ actionSublevel R F (-(k : ℝ)) := by
    have h2 : z - b (k + 1) ∈ actionSublevel R F (-(k : ℝ)) :=
      monotone_actionSublevel (by push_cast; linarith) (hzb (k + 1))
    have heq : b (k + 1) - b k = (z - b k) - (z - b (k + 1)) := by abel
    exact heq ▸ sub_mem (hzb k) h2
  choose u hu_sub hdu using fun k : ℕ ↦
    hδ.2 (-(k : ℝ)) (b (k + 1) - b k) (hdiff_range k) (hdiff_sub k)
  let X : ℕ → NovikovModule R F := fun m ↦ x₀ + ∑ k ∈ Finset.range m, u k
  have hcauchy : CauchySeq X := by
    rw [hasBasis_uniformity.cauchySeq_iff]
    intro C _
    obtain ⟨N, hN⟩ := exists_nat_gt (δ - C)
    have hsum_mem : ∀ p q : ℕ, N ≤ p → p ≤ q → X q - X p ∈ potentialFiltration R F C := by
      intro p q hp hpq
      have htel : X q - X p = ∑ k ∈ Finset.Ico p q, u k := by
        simp only [X]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_range_add_sum_Ico u hpq, add_sub_cancel_left]
      rw [htel, ← mem_actionSublevel_iff_mem_potentialFiltration]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hp.trans (Finset.mem_Ico.mp hk).1)
      exact monotone_actionSublevel (by linarith) (hu_sub k)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hsum_mem m n hm hmn
    · change X n - X m ∈ potentialFiltration R F C
      rw [← neg_mem_iff, neg_sub]
      exact hsum_mem n m hn hnm
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdX_eq (m : ℕ) : d (X m) = b m := by
    simp only [X, map_add, map_sum, hx₀, hdu, Finset.sum_range_sub, add_sub_cancel]
  have hb_lim : Tendsto b atTop (𝓝 z) := by
    rw [(hasBasis_nhds z).tendsto_right_iff]
    intro C _
    obtain ⟨N, hN⟩ := exists_nat_gt (-C)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hmC : -(m : ℝ) ≤ C := by linarith
    have hsub := monotone_potentialFiltration hmC (hzb m)
    rwa [← neg_mem_iff, neg_sub] at hsub
  have hdX_lim : Tendsto (fun m ↦ d (X m)) atTop (𝓝 (d x)) :=
    (hfilt.continuous.tendsto x).comp hx_lim
  exact ⟨x, tendsto_nhds_unique (by simpa only [hdX_eq] using hdX_lim) hb_lim⟩

/-- Topological closedness of $\mathrm{im}(d)$ under finite boundary depth: if $d$ preserves the
action filtration and admits a uniform boundary-depth bound $\delta \ge 0$, then
`LinearMap.range d` is closed in the potential-cutoff topology on `NovikovModule R F`. -/
theorem isClosed_range_of_hasBoundaryDepthBound {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    (hfilt : PreservesActionFiltration d) {δ : ℝ} (hδ : HasBoundaryDepthBound d δ) :
    IsClosed (LinearMap.range d : Set (NovikovModule R F)) := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  refine mem_range_of_approx_of_hasBoundaryDepthBound hfilt hδ fun C ↦ ?_
  obtain ⟨b, hb_nhds, hb_range⟩ :=
    mem_closure_iff_nhds.mp hz _ ((hasBasis_nhds z).mem_of_mem trivial (i := C))
  refine ⟨b, hb_range, ?_⟩
  rw [mem_actionSublevel_iff_mem_potentialFiltration, ← neg_mem_iff, neg_sub]
  exact hb_nhds

/-- If $d$ preserves the action filtration and has finite boundary depth $\beta(d, F) < \top$, then
`LinearMap.range d` is closed in the potential-cutoff topology. -/
theorem isClosed_range_of_boundaryDepth_lt_top {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    (hfilt : PreservesActionFiltration d) (hβ : boundaryDepth d < ⊤) :
    IsClosed (LinearMap.range d : Set (NovikovModule R F)) :=
  let ⟨_, hδ⟩ := boundaryDepth_lt_top_iff.mp hβ
  isClosed_range_of_hasBoundaryDepthBound hfilt hδ

end BoundaryDepth

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

variable {R : Type*} [Ring R]

/-- Two-point potential $F \colon \mathrm{Fin}\,2 \to \mathbb{R}$ sending $0 \mapsto 0$ and
$1 \mapsto 1$. -/
def finTwoPotential : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)

/-- Value of `finTwoPotential` at `0`. -/
@[simp, grind =]
theorem finTwoPotential_zero : finTwoPotential 0 = 0 := by simp [finTwoPotential]

/-- Value of `finTwoPotential` at `1`. -/
@[simp, grind =]
theorem finTwoPotential_one : finTwoPotential 1 = 1 := by simp [finTwoPotential]

variable (R) in
/-- Filtration-preserving square-zero differential on `NovikovModule R finTwoPotential` sending
generator `1` (at action `1`) to generator `0` (at action `0`). -/
def finTwoDifferential :
    NovikovModule R finTwoPotential →ₗ[R] NovikovModule R finTwoPotential where
  toFun a := single 0 (a.val 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Coefficient evaluation of `finTwoDifferential R a` at `i : Fin 2`. -/
@[simp, grind =]
theorem finTwoDifferential_apply_val (a : NovikovModule R finTwoPotential) (i : Fin 2) :
    (finTwoDifferential R a).val i = if i = 0 then a.val 1 else 0 := by
  fin_cases i <;> simp [finTwoDifferential]

/-- Over any `[Nontrivial R]`, some $R$-linear map on `NovikovModule R finTwoPotential` shifts
action by at most $1$ while failing to preserve the action filtration. -/
theorem exists_shiftsActionBy_not_preservesActionFiltration [Nontrivial R] :
    ∃ f : NovikovModule R finTwoPotential →ₗ[R] NovikovModule R finTwoPotential,
      ShiftsActionBy f 1 ∧ ¬ PreservesActionFiltration f := by
  let f : NovikovModule R finTwoPotential →ₗ[R] NovikovModule R finTwoPotential :=
    { toFun := fun a ↦ single 1 (a.val 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  refine ⟨f, fun c a ha ↦ ?_, fun hpres ↦ ?_⟩
  · rw [mem_actionSublevel] at ha ⊢
    intro i hi; fin_cases i
    · simp [f]
    · simp only [Fin.mk_one, finTwoPotential_one] at hi
      simp [f, ha 0 (by simp; linarith)]
  · have hmem0 : (single (0 : Fin 2) (1 : R) : NovikovModule R finTwoPotential) ∈
        actionSublevel R finTwoPotential 0 := by
      rw [mem_actionSublevel]; intro i hi; fin_cases i <;> [simp at hi; simp]
    have hf1 := mem_actionSublevel.mp (hpres 0 _ hmem0) 1 (by simp)
    simp [f] at hf1

private lemma hasBoundaryDepthBound_finTwoDifferential_one :
    HasBoundaryDepthBound (finTwoDifferential R) 1 := by
  refine ⟨zero_le_one, fun c b hb hbc ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hb
  refine ⟨single 1 (w.val 1), ?_, by ext i; fin_cases i <;> simp⟩
  rw [mem_actionSublevel]
  intro i hi; fin_cases i
  · simp
  · simp only [Fin.mk_one, finTwoPotential_one] at hi
    have hw1 : w.val 1 = 0 := by simpa using mem_actionSublevel.mp hbc 0 (by simp; linarith)
    simp [hw1]

private lemma not_hasBoundaryDepthBound_finTwoDifferential_of_lt_one [Nontrivial R]
    {δ : ℝ} (hδ : δ < 1) : ¬ HasBoundaryDepthBound (finTwoDifferential R) δ := by
  rintro ⟨-, h⟩
  have hmem_range : (single (0 : Fin 2) (1 : R) : NovikovModule R finTwoPotential) ∈
      LinearMap.range (finTwoDifferential R) :=
    ⟨single 1 1, by ext i; fin_cases i <;> simp⟩
  have hmem_sub : (single (0 : Fin 2) (1 : R) : NovikovModule R finTwoPotential) ∈
      actionSublevel R finTwoPotential 0 := by
    rw [mem_actionSublevel]; intro i hi; fin_cases i <;> [simp at hi; simp]
  obtain ⟨x, hx, hdx⟩ := h 0 _ hmem_range hmem_sub
  have hx1_zero : x.val 1 = 0 := mem_actionSublevel.mp hx 1 (by simp; linarith)
  have hdx0 := congrArg (fun u ↦ u.val 0) hdx
  simp [hx1_zero] at hdx0

/-- Over any nontrivial ring $R$ (such as $\mathbb{Z}$ or $\mathbb{Q}$), `finTwoDifferential R`
has exact positive boundary depth $\beta = 1$, strictly separating it from `0` ($\beta = 0$). -/
@[simp, grind =]
theorem boundaryDepth_finTwoDifferential [Nontrivial R] :
    boundaryDepth (finTwoDifferential R) = 1 := by
  refine le_antisymm ?_ ?_
  · have h1 := boundaryDepth_le_of_hasBoundaryDepthBound
      (hasBoundaryDepthBound_finTwoDifferential_one (R := R))
    rwa [ENNReal.ofReal_one] at h1
  · rw [boundaryDepth_def, le_sInf_iff]
    rintro _ ⟨δ, hδ, rfl⟩
    exact ENNReal.one_le_ofReal.mpr (not_lt.mp fun hlt ↦
      not_hasBoundaryDepthBound_finTwoDifferential_of_lt_one hlt hδ)

end Witnesses

end TauCeti.NovikovModule
