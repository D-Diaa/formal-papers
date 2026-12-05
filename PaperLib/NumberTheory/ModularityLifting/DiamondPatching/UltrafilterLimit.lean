module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Diamond–Fujiwara Ultrafilter Stabilization and Inverse-Limit Module Patching

This module develops the ultrafilter stabilization and finite-quotient inverse-limit patching
machinery introduced by Taylor–Wiles (1995), refined by Diamond (1997) and Fujiwara, and
recast in ultrafilter language by Thorne (2012) and Scholze (2015).

In modularity lifting over $\mathcal{O}$, auxiliary Taylor–Wiles prime sets $Q_N$ ($N \in
\mathbb{N}$) produce stage-$N$ Galois deformation rings $R_{Q_N}$ and Hecke modules $H_{Q_N}$ over
finite-free group rings $\mathcal{O}[\Delta_{Q_N}]$ rather than a fixed inverse system as $N$
varies. Reducing modulo open ideals $\mathfrak{a}_m \subseteq S_\infty =
\mathcal{O}\llbracket y_1, \dots, y_g \rrbracket$ produces finite quotients $M_m$ and $R_m$ in
which stage-$N$ data exist and satisfy transition compatibility only up to congruence depth
$m \le m' \le N$. Passing along a non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$
simultaneously stabilizes every finite fiber while discarding bounded transient stages $N < m'$,
assembling globally compatible inverse-limit modules $M_\infty = \varprojlim_m M_m$ and compatible
$R_\infty$-module actions commuting with $S_\infty$.

## Main declarations

* `NumberTheory.ModularityLifting.UltrafilterLimit.IsNonPrincipalUltrafilter`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.exists_isNonPrincipalUltrafilter`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.isNonPrincipalUltrafilter_iff_forall_ne_pure`:
  non-principal ultrafilters on $\mathbb{N}$ (extending `Filter.atTop`), unconditional existence,
  explicit witnesses, tail membership, finite/singleton exclusion, and the dichotomy against
  principal ultrafilters `pure n`.
* `NumberTheory.ModularityLifting.UltrafilterLimit.exists_unique_eventually_eq_ultrafilter`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterStabilize`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterStabilize_comp`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterStabilize_congr_atTop`:
  unique ultrafilter limit value of any sequence in a `Finite` carrier, functoriality under unary
  and binary maps, algebraic preservation (`LinearMap` and `RingHom`), and tail congruence.
* `NumberTheory.ModularityLifting.UltrafilterLimit.InverseLimitMod`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.limitProj`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.limitLift`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterSection`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.surjective_limitProj_of_surjective_transitions`:
  the patched inverse-limit $S$-module $\varprojlim_m M_m$, its universal property, ultrafilter
  patching of stage-$N$ approximations compatible up to level $N$, preservation of non-zero
  mod-$\mathfrak{m}$ coinvariant classes at level $0$, and Mittag–Leffler surjectivity of all
  projection maps for surjective transitions between finite modules.
* `NumberTheory.ModularityLifting.UltrafilterLimit.InverseLimitRing`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterPatchedRingHom`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterStabilizeAction`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.ultrafilterPatchedEndRingHom`:
  inverse-limit rings $\varprojlim_m R_m$, ultrafilter patching of level-$N$ ring homomorphisms,
  and ultrafilter patching of stage-$N$ bilinear module actions into an $S$-linear action
  $R_\infty \to \mathrm{End}_S(M_\infty)$.
* `NumberTheory.ModularityLifting.UltrafilterLimit.zmodPowLinearTransition`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.truncatedDiagApprox`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.not_compatible_ultrafilterStabilize_pure`,
  `NumberTheory.ModularityLifting.UltrafilterLimit.id_fiber_notMem_of_isNonPrincipalUltrafilter`:
  concrete $p$-adic quotient towers $\mathbb{Z}/p^{m+1}\mathbb{Z}$ ($p = 3, 5$), alternating and
  level-$N$-truncated diagonal witnesses over $\mathbb{Z}/2\mathbb{Z}$, and sharpness of both
  non-principality of $\mathcal{U}$ and finiteness of the quotient fibers.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. (2) **141** (1995), no. 3, 553–572.
* F. Diamond, *The Taylor–Wiles construction and multiplicity one*,
  Invent. Math. **128** (1997), no. 2, 379–391.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855–920.
* P. Scholze, On torsion in the cohomology of locally symmetric varieties,
  Ann. of Math. (2) 182 (2015), no. 3, 945–1066.
-/

@[expose] public section

namespace NumberTheory.ModularityLifting.UltrafilterLimit

open Filter Set

/-! ### 1. Non-Principal Ultrafilters on `ℕ` -/

/-- An ultrafilter `U` on `ℕ` is **non-principal** (or free) if it refines `Filter.atTop` — i.e.,
`(U : Filter ℕ) ≤ Filter.atTop` in Mathlib's reverse-inclusion order on filters, meaning that
every cofinite tail `{N : ℕ | N₀ ≤ N}` belongs to `U`
(`\label{def:tw06-nonprincipal-ultrafilter}`). -/
def IsNonPrincipalUltrafilter (U : Ultrafilter ℕ) : Prop :=
  (U : Filter ℕ) ≤ Filter.atTop

/-- Definitional unfolding of `IsNonPrincipalUltrafilter`
(`\label{def:tw06-nonprincipal-ultrafilter}`). -/
theorem isNonPrincipalUltrafilter_iff (U : Ultrafilter ℕ) :
    IsNonPrincipalUltrafilter U ↔ (U : Filter ℕ) ≤ Filter.atTop :=
  Iff.rfl

/-- Characterization of `IsNonPrincipalUltrafilter` via `Filter.cofinite`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem isNonPrincipalUltrafilter_iff_le_cofinite (U : Ultrafilter ℕ) :
    IsNonPrincipalUltrafilter U ↔ (U : Filter ℕ) ≤ Filter.cofinite := by
  rw [IsNonPrincipalUltrafilter, Nat.cofinite_eq_atTop]

/-- Canonical choice of a non-principal ultrafilter extending `Filter.atTop` on `ℕ`
(`\label{prop:tw06-nonprincipal-properties}`). -/
noncomputable def defaultNonPrincipalUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of Filter.atTop

/-- `defaultNonPrincipalUltrafilter` is a non-principal ultrafilter on `ℕ`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem isNonPrincipalUltrafilter_defaultNonPrincipalUltrafilter :
    IsNonPrincipalUltrafilter defaultNonPrincipalUltrafilter :=
  Ultrafilter.of_le Filter.atTop

/-- Mathlib's cofinite `Filter.hyperfilter ℕ` is a non-principal ultrafilter on `ℕ`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem isNonPrincipalUltrafilter_hyperfilter :
    IsNonPrincipalUltrafilter (Filter.hyperfilter ℕ) :=
  Nat.hyperfilter_le_atTop

/-- Unconditional existence of a non-principal ultrafilter on `ℕ` via `Ultrafilter.exists_le`
applied to `Filter.atTop_neBot` (`\label{prop:tw06-nonprincipal-properties}`). -/
theorem exists_isNonPrincipalUltrafilter :
    ∃ U : Ultrafilter ℕ, IsNonPrincipalUltrafilter U :=
  Ultrafilter.exists_le Filter.atTop

/-- Every upper tail `{N : ℕ | N₀ ≤ N}` belongs to any non-principal ultrafilter `U`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem mem_of_ge_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) (N₀ : ℕ) : {N : ℕ | N₀ ≤ N} ∈ U :=
  Ultrafilter.mem_coe.mp (hU (Filter.mem_atTop N₀))

/-- Pushforward of a non-principal ultrafilter along `N ↦ N + c` remains non-principal
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem IsNonPrincipalUltrafilter.map_add_const {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) (c : ℕ) :
    IsNonPrincipalUltrafilter (U.map (· + c)) := by
  rw [IsNonPrincipalUltrafilter, Ultrafilter.coe_map, Filter.map_le_iff_le_comap]
  intro s hs
  rw [Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  rw [Filter.mem_atTop_sets] at ht
  obtain ⟨N₀, hN₀⟩ := ht
  refine Filter.mem_of_superset (hU (Filter.mem_atTop N₀)) ?_
  intro N hN
  exact hts (hN₀ (N + c) (Nat.le_add_right_of_le hN))

/-- Shifted non-principal ultrafilter producer `(Filter.hyperfilter ℕ).map (· + 1)`
(`\label{prop:tw06-nonprincipal-properties}`). -/
noncomputable def shiftedHyperfilter : Ultrafilter ℕ :=
  (Filter.hyperfilter ℕ).map (· + 1)

/-- `shiftedHyperfilter` is a non-principal ultrafilter on `ℕ`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem isNonPrincipalUltrafilter_shiftedHyperfilter :
    IsNonPrincipalUltrafilter shiftedHyperfilter :=
  isNonPrincipalUltrafilter_hyperfilter.map_add_const 1

/-- No finite subset of `ℕ` belongs to a non-principal ultrafilter
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem finite_notMem_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {s : Set ℕ} (hs : s.Finite) : s ∉ (U : Filter ℕ) := by
  intro hsU
  have hle : (U : Filter ℕ) ≤ Filter.cofinite :=
    (isNonPrincipalUltrafilter_iff_le_cofinite U).mp hU
  exact Filter.compl_notMem hsU (hle hs.compl_mem_cofinite)

/-- The complement of any finite subset of `ℕ` belongs to every non-principal ultrafilter
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem compl_mem_of_finite_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {s : Set ℕ} (hs : s.Finite) : sᶜ ∈ U :=
  Ultrafilter.compl_mem_iff_notMem.mpr (finite_notMem_of_isNonPrincipalUltrafilter hU hs)

/-- Singleton exclusion: `{n}` never belongs to a non-principal ultrafilter on `ℕ`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem singleton_notMem_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) (n : ℕ) : ({n} : Set ℕ) ∉ (U : Filter ℕ) :=
  finite_notMem_of_isNonPrincipalUltrafilter hU (Set.finite_singleton n)

/-- Every member of a non-principal ultrafilter on `ℕ` is infinite
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem infinite_of_mem_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {s : Set ℕ} (hs : s ∈ U) : s.Infinite :=
  fun hfin ↦ finite_notMem_of_isNonPrincipalUltrafilter hU hfin hs

/-- Every member of a non-principal ultrafilter on `ℕ` contains elements above any threshold `N₀`
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem exists_ge_mem_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {s : Set ℕ} (hs : s ∈ U) (N₀ : ℕ) :
    ∃ N ≥ N₀, N ∈ s := by
  have htail : {N : ℕ | N₀ ≤ N} ∈ (U : Filter ℕ) :=
    mem_of_ge_of_isNonPrincipalUltrafilter hU N₀
  obtain ⟨N, hN_ge, hN_s⟩ := Filter.nonempty_of_mem (Filter.inter_mem htail hs)
  exact ⟨N, hN_ge, hN_s⟩

/-- No principal ultrafilter `pure n` is non-principal
(`\label{prop:tw06-nonprincipal-properties}`). -/
theorem not_isNonPrincipalUltrafilter_pure (n : ℕ) : ¬ IsNonPrincipalUltrafilter (pure n) := by
  intro hpure
  have hmem : ({n} : Set ℕ) ∈ ((pure n : Ultrafilter ℕ) : Filter ℕ) := by simp
  exact singleton_notMem_of_isNonPrincipalUltrafilter hpure n hmem

/-- Simp form of `not_isNonPrincipalUltrafilter_pure`
(`\label{prop:tw06-nonprincipal-properties}`). -/
@[simp]
theorem isNonPrincipalUltrafilter_pure_iff (n : ℕ) :
    IsNonPrincipalUltrafilter (pure n) ↔ False :=
  iff_false_intro (not_isNonPrincipalUltrafilter_pure n)

/-- Exact dichotomy on `Ultrafilter ℕ`: an ultrafilter refines `Filter.atTop` if and only if it is
not equal to `pure n` for any `n : ℕ` (`\label{prop:tw06-nonprincipal-properties}`). -/
theorem isNonPrincipalUltrafilter_iff_forall_ne_pure (U : Ultrafilter ℕ) :
    IsNonPrincipalUltrafilter U ↔ ∀ n : ℕ, U ≠ pure n := by
  rw [isNonPrincipalUltrafilter_iff_le_cofinite]
  constructor
  · intro hle n hEq
    subst hEq
    exact not_isNonPrincipalUltrafilter_pure n
      ((isNonPrincipalUltrafilter_iff_le_cofinite (pure n)).mpr hle)
  · intro hne
    rcases Ultrafilter.le_cofinite_or_eq_pure U with hle | ⟨n, hn⟩
    · exact hle
    · exact False.elim (hne n hn)

/-! ### 2. Finite-Carrier Ultrafilter Stabilization (`ultrafilterStabilize`) -/

/-- **Finite-Carrier Ultrafilter Stabilization Theorem**
(`\label{thm:tw06-finite-stabilization}`): for any ultrafilter `U` on `ℕ`, any finite carrier `α`,
and any sequence `f : ℕ → α`, there exists a unique value `a : α` on which `f` is `U`-eventually
constant (`{N : ℕ | f N = a} ∈ U`). -/
theorem exists_unique_eventually_eq_ultrafilter (U : Ultrafilter ℕ) {α : Type*} [Finite α]
    (f : ℕ → α) : ∃! a : α, {N : ℕ | f N = a} ∈ (U : Filter ℕ) := by
  have hexAll : ∀ᶠ N in (U : Filter ℕ), ∃ a : α, f N = a :=
    Filter.Eventually.of_forall (fun N ↦ ⟨f N, rfl⟩)
  obtain ⟨a, ha⟩ :=
    (Ultrafilter.eventually_exists_iff (f := U) (P := fun a N ↦ f N = a)).mp hexAll
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  obtain ⟨N, hNb, hNa⟩ := Filter.nonempty_of_mem (Filter.inter_mem hb ha)
  exact hNb.symm.trans hNa

/-- The **ultrafilter limit** (or stabilization value) of `f : ℕ → α` in a finite type `α` along
`U : Ultrafilter ℕ` (`\label{thm:tw06-finite-stabilization}`). Since `f 0 : α` witnesses
inhabitedness automatically, no `[Nonempty α]` hypothesis is required. -/
noncomputable def ultrafilterStabilize (U : Ultrafilter ℕ) {α : Type*} [Finite α]
    (f : ℕ → α) : α :=
  (exists_unique_eventually_eq_ultrafilter U f).choose

/-- Every sequence `f : ℕ → α` into a finite type agrees with `ultrafilterStabilize U f` on a
member of `U` (`\label{thm:tw06-finite-stabilization}`). -/
theorem eventually_eq_ultrafilterStabilize (U : Ultrafilter ℕ) {α : Type*} [Finite α]
    (f : ℕ → α) : {N : ℕ | f N = ultrafilterStabilize U f} ∈ U :=
  (exists_unique_eventually_eq_ultrafilter U f).choose_spec.1

/-- If `{N : ℕ | f N = a} ∈ U`, then `ultrafilterStabilize U f = a`
(`\label{thm:tw06-finite-stabilization}`). -/
theorem ultrafilterStabilize_eq_of_mem (U : Ultrafilter ℕ) {α : Type*} [Finite α]
    {f : ℕ → α} {a : α} (ha : {N : ℕ | f N = a} ∈ (U : Filter ℕ)) :
    ultrafilterStabilize U f = a :=
  ((exists_unique_eventually_eq_ultrafilter U f).choose_spec.2 a ha).symm

/-- Membership characterization of `ultrafilterStabilize`: the limit equals `a` if and only if
`{N : ℕ | f N = a} ∈ U` (`\label{thm:tw06-finite-stabilization}`). -/
theorem ultrafilterStabilize_eq_iff (U : Ultrafilter ℕ) {α : Type*} [Finite α]
    (f : ℕ → α) (a : α) :
    ultrafilterStabilize U f = a ↔ {N : ℕ | f N = a} ∈ (U : Filter ℕ) := by
  constructor
  · intro hEq
    rw [← hEq]
    exact eventually_eq_ultrafilterStabilize U f
  · exact ultrafilterStabilize_eq_of_mem U

/-- Constant sequences stabilize to their constant value along any ultrafilter
(`\label{prop:tw06-stabilize-functoriality}`). -/
@[simp]
theorem ultrafilterStabilize_const (U : Ultrafilter ℕ) {α : Type*} [Finite α] (a : α) :
    ultrafilterStabilize U (fun _ ↦ a) = a :=
  ultrafilterStabilize_eq_of_mem U (Filter.Eventually.of_forall (fun _ ↦ rfl))

/-- Along a principal ultrafilter `pure n`, stabilization evaluates at stage `n`
(`\label{prop:tw06-stabilize-functoriality}`). -/
@[simp]
theorem ultrafilterStabilize_pure (n : ℕ) {α : Type*} [Finite α] (f : ℕ → α) :
    ultrafilterStabilize (pure n) f = f n := by
  apply ultrafilterStabilize_eq_of_mem
  simp

/-- Ultrafilter congruence: sequences agreeing on a member of `U` have equal ultrafilter limits
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_congr {U : Ultrafilter ℕ} {α : Type*} [Finite α]
    {f₁ f₂ : ℕ → α} (h : {N : ℕ | f₁ N = f₂ N} ∈ (U : Filter ℕ)) :
    ultrafilterStabilize U f₁ = ultrafilterStabilize U f₂ := by
  apply ultrafilterStabilize_eq_of_mem
  have h₂ : {N : ℕ | f₂ N = ultrafilterStabilize U f₂} ∈ (U : Filter ℕ) :=
    eventually_eq_ultrafilterStabilize U f₂
  refine Filter.mem_of_superset (Filter.inter_mem h h₂) ?_
  rintro N ⟨hN₁₂, hN₂⟩
  exact hN₁₂.trans hN₂

/-- **Tail Congruence (`ultrafilterStabilize_congr_atTop`)**
(`\label{prop:tw06-stabilize-functoriality}`): along a non-principal ultrafilter `U`, modifying
finitely many initial stages of a sequence does not change its ultrafilter limit. -/
theorem ultrafilterStabilize_congr_atTop {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {α : Type*} [Finite α] {f₁ f₂ : ℕ → α}
    (h : ∃ N₀ : ℕ, ∀ N ≥ N₀, f₁ N = f₂ N) :
    ultrafilterStabilize U f₁ = ultrafilterStabilize U f₂ := by
  obtain ⟨N₀, hN₀⟩ := h
  apply ultrafilterStabilize_congr
  refine Filter.mem_of_superset (mem_of_ge_of_isNonPrincipalUltrafilter hU N₀) ?_
  intro N hN
  exact hN₀ N hN

/-- **Unary Functoriality (`ultrafilterStabilize_comp`)**
(`\label{prop:tw06-stabilize-functoriality}`): `ultrafilterStabilize U` commutes with arbitrary
maps `g : α → β` between finite carriers. -/
theorem ultrafilterStabilize_comp (U : Ultrafilter ℕ) {α β : Type*} [Finite α] [Finite β]
    (g : α → β) (f : ℕ → α) :
    ultrafilterStabilize U (g ∘ f) = g (ultrafilterStabilize U f) := by
  apply ultrafilterStabilize_eq_of_mem
  refine Filter.mem_of_superset (eventually_eq_ultrafilterStabilize U f) ?_
  intro N hN
  exact congrArg g hN

/-- **Binary Functoriality (`ultrafilterStabilize_comp₂`)**
(`\label{prop:tw06-stabilize-functoriality}`): `ultrafilterStabilize U` commutes with any binary
operation `op : α → β → γ` across finite carriers. -/
theorem ultrafilterStabilize_comp₂ (U : Ultrafilter ℕ) {α β γ : Type*}
    [Finite α] [Finite β] [Finite γ] (op : α → β → γ) (f₁ : ℕ → α) (f₂ : ℕ → β) :
    ultrafilterStabilize U (fun N ↦ op (f₁ N) (f₂ N)) =
      op (ultrafilterStabilize U f₁) (ultrafilterStabilize U f₂) := by
  apply ultrafilterStabilize_eq_of_mem
  have h₁ : {N : ℕ | f₁ N = ultrafilterStabilize U f₁} ∈ (U : Filter ℕ) :=
    eventually_eq_ultrafilterStabilize U f₁
  have h₂ : {N : ℕ | f₂ N = ultrafilterStabilize U f₂} ∈ (U : Filter ℕ) :=
    eventually_eq_ultrafilterStabilize U f₂
  refine Filter.mem_of_superset (Filter.inter_mem h₁ h₂) ?_
  rintro N ⟨hN₁, hN₂⟩
  change op (f₁ N) (f₂ N) = op (ultrafilterStabilize U f₁) (ultrafilterStabilize U f₂)
  rw [hN₁, hN₂]

/-- Product compatibility of `ultrafilterStabilize`
(`\label{prop:tw06-stabilize-functoriality}`). -/
@[simp]
theorem ultrafilterStabilize_prodMk (U : Ultrafilter ℕ) {α β : Type*} [Finite α] [Finite β]
    (f₁ : ℕ → α) (f₂ : ℕ → β) :
    ultrafilterStabilize U (fun N ↦ (f₁ N, f₂ N)) =
      (ultrafilterStabilize U f₁, ultrafilterStabilize U f₂) :=
  ultrafilterStabilize_comp₂ U Prod.mk f₁ f₂

/-- Addition commutes with `ultrafilterStabilize` on any finite additive magma
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_add (U : Ultrafilter ℕ) {M : Type*} [Finite M] [Add M]
    (f₁ f₂ : ℕ → M) :
    ultrafilterStabilize U (fun N ↦ f₁ N + f₂ N) =
      ultrafilterStabilize U f₁ + ultrafilterStabilize U f₂ :=
  ultrafilterStabilize_comp₂ U (· + ·) f₁ f₂

/-- Negation commutes with `ultrafilterStabilize` on any finite type with negation
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_neg (U : Ultrafilter ℕ) {M : Type*} [Finite M] [Neg M] (f : ℕ → M) :
    ultrafilterStabilize U (fun N ↦ -f N) = -ultrafilterStabilize U f :=
  ultrafilterStabilize_comp U Neg.neg f

/-- Subtraction commutes with `ultrafilterStabilize` on any finite type with subtraction
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_sub (U : Ultrafilter ℕ) {M : Type*} [Finite M] [Sub M]
    (f₁ f₂ : ℕ → M) :
    ultrafilterStabilize U (fun N ↦ f₁ N - f₂ N) =
      ultrafilterStabilize U f₁ - ultrafilterStabilize U f₂ :=
  ultrafilterStabilize_comp₂ U (· - ·) f₁ f₂

/-- Multiplication commutes with `ultrafilterStabilize` on any finite multiplicative magma
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_mul (U : Ultrafilter ℕ) {R : Type*} [Finite R] [Mul R]
    (f₁ f₂ : ℕ → R) :
    ultrafilterStabilize U (fun N ↦ f₁ N * f₂ N) =
      ultrafilterStabilize U f₁ * ultrafilterStabilize U f₂ :=
  ultrafilterStabilize_comp₂ U (· * ·) f₁ f₂

/-- Scalar multiplication by a fixed `s : S` commutes with `ultrafilterStabilize`
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_const_smul (U : Ultrafilter ℕ) {S M : Type*} [Finite M] [SMul S M]
    (s : S) (f : ℕ → M) :
    ultrafilterStabilize U (fun N ↦ s • f N) = s • ultrafilterStabilize U f :=
  ultrafilterStabilize_comp U (fun m ↦ s • m) f

/-- Simultaneous scalar multiplication `fR N • fM N` commutes with `ultrafilterStabilize`
(`\label{prop:tw06-stabilize-functoriality}`). -/
theorem ultrafilterStabilize_smul (U : Ultrafilter ℕ) {R M : Type*}
    [Finite R] [Finite M] [SMul R M] (fR : ℕ → R) (fM : ℕ → M) :
    ultrafilterStabilize U (fun N ↦ fR N • fM N) =
      ultrafilterStabilize U fR • ultrafilterStabilize U fM :=
  ultrafilterStabilize_comp₂ U (· • ·) fR fM

/-- Bundled `S`-linear ultrafilter limit map `(ℕ → M) →ₗ[S] M` for a finite `S`-module `M`
(`\label{prop:tw06-stabilize-functoriality}`). -/
noncomputable def ultrafilterStabilizeLinearMap (U : Ultrafilter ℕ) (S : Type*) [Semiring S]
    (M : Type*) [AddCommMonoid M] [Module S M] [Finite M] : (ℕ → M) →ₗ[S] M where
  toFun := ultrafilterStabilize U
  map_add' := ultrafilterStabilize_add U
  map_smul' := ultrafilterStabilize_const_smul U

/-- Evaluation of `ultrafilterStabilizeLinearMap` (`\label{prop:tw06-stabilize-functoriality}`). -/
@[simp]
theorem ultrafilterStabilizeLinearMap_apply (U : Ultrafilter ℕ) (S : Type*) [Semiring S]
    (M : Type*) [AddCommMonoid M] [Module S M] [Finite M] (f : ℕ → M) :
    ultrafilterStabilizeLinearMap U S M f = ultrafilterStabilize U f :=
  rfl

/-- Bundled ring homomorphism `(ℕ → R) →+* R` given by `ultrafilterStabilize U` on a finite
semiring `R` (`\label{prop:tw06-stabilize-functoriality}`). -/
noncomputable def ultrafilterStabilizeRingHom (U : Ultrafilter ℕ) (R : Type*)
    [NonAssocSemiring R] [Finite R] : (ℕ → R) →+* R where
  toFun := ultrafilterStabilize U
  map_one' := ultrafilterStabilize_const U 1
  map_mul' := ultrafilterStabilize_mul U
  map_zero' := ultrafilterStabilize_const U 0
  map_add' := ultrafilterStabilize_add U

/-- Evaluation of `ultrafilterStabilizeRingHom` (`\label{prop:tw06-stabilize-functoriality}`). -/
@[simp]
theorem ultrafilterStabilizeRingHom_apply (U : Ultrafilter ℕ) (R : Type*)
    [NonAssocSemiring R] [Finite R] (f : ℕ → R) :
    ultrafilterStabilizeRingHom U R f = ultrafilterStabilize U f :=
  rfl

/-! ### 3. Patched Inverse-Limit `S`-Modules & Ultrafilter Compactness -/

section InverseLimitMod

variable {S : Type*} [Semiring S]

/-- The **patched inverse-limit `S`-module** $\varprojlim_m M_m$ of an inverse tower of `S`-modules
`M : ℕ → Type*` connected by transition linear maps `π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m`
(`\label{def:tw06-inverse-limit-mod}`). -/
def InverseLimitMod {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) : Type _ :=
  { x : ∀ m : ℕ, M m // ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), π h (x m') = x m }

namespace InverseLimitMod

section AddCommMonoid

variable {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
variable {π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m}

instance instCoeFun : CoeFun (InverseLimitMod π) (fun _ ↦ ∀ m : ℕ, M m) := ⟨Subtype.val⟩

/-- Coordinatewise extensionality for `InverseLimitMod π`. -/
@[ext]
theorem ext {x y : InverseLimitMod π} (h : ∀ m : ℕ, x m = y m) : x = y :=
  Subtype.ext (funext h)

/-- Transition coherence of any section `x : InverseLimitMod π`. -/
@[simp]
theorem map_transition (x : InverseLimitMod π) {m m' : ℕ} (h : m ≤ m') : π h (x m') = x m :=
  x.2 h

instance instZero : Zero (InverseLimitMod π) := ⟨⟨0, fun _ _ h ↦ map_zero (π h)⟩⟩

instance instAdd : Add (InverseLimitMod π) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, fun _ _ h ↦ by simp [x.2 h, y.2 h]⟩⟩

instance instSMul : SMul S (InverseLimitMod π) :=
  ⟨fun c x ↦ ⟨c • x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

instance instSMulNat : SMul ℕ (InverseLimitMod π) :=
  ⟨fun n x ↦ ⟨n • x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

@[simp] theorem zero_apply (m : ℕ) : (0 : InverseLimitMod π) m = 0 := rfl

@[simp] theorem add_apply (x y : InverseLimitMod π) (m : ℕ) : (x + y) m = x m + y m := rfl

@[simp] theorem smul_apply (s : S) (x : InverseLimitMod π) (m : ℕ) : (s • x) m = s • x m := rfl

instance instAddCommMonoid : AddCommMonoid (InverseLimitMod π) :=
  Subtype.val_injective.addCommMonoid Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module S (InverseLimitMod π) :=
  Function.Injective.module S
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    Subtype.val_injective (fun _ _ ↦ rfl)

instance instInhabited : Inhabited (InverseLimitMod π) := ⟨0⟩

end AddCommMonoid

section AddCommGroup

variable {R₀ : Type*} [Ring R₀] {M : ℕ → Type*} [∀ m, AddCommGroup (M m)] [∀ m, Module R₀ (M m)]
variable {π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[R₀] M m}

instance instNeg : Neg (InverseLimitMod π) := ⟨fun x ↦ ⟨-x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

instance instSub : Sub (InverseLimitMod π) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, fun _ _ h ↦ by simp [x.2 h, y.2 h]⟩⟩

instance instSMulInt : SMul ℤ (InverseLimitMod π) :=
  ⟨fun z x ↦ ⟨z • x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

@[simp] theorem neg_apply (x : InverseLimitMod π) (m : ℕ) : (-x) m = -x m := rfl

@[simp] theorem sub_apply (x y : InverseLimitMod π) (m : ℕ) : (x - y) m = x m - y m := rfl

instance instAddCommGroup : AddCommGroup (InverseLimitMod π) :=
  Subtype.val_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end AddCommGroup

end InverseLimitMod

/-- Canonical `S`-linear level-`m` projection `limitProj π m : InverseLimitMod π →ₗ[S] M m`
(`\label{def:tw06-inverse-limit-mod}`). -/
def limitProj {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (m : ℕ) :
    InverseLimitMod π →ₗ[S] M m where
  toFun x := x m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `limitProj` (`\label{def:tw06-inverse-limit-mod}`). -/
@[simp]
theorem limitProj_apply {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (m : ℕ) (x : InverseLimitMod π) :
    limitProj π m x = x m :=
  rfl

/-- Compatibility of `limitProj` with the transition maps `π h`
(`\label{def:tw06-inverse-limit-mod}`). -/
@[simp]
theorem transition_comp_limitProj {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) {m m' : ℕ} (h : m ≤ m') :
    (π h).comp (limitProj π m') = limitProj π m := by
  ext x
  exact x.2 h

/-- Universal lift of a compatible cone `f : ∀ m : ℕ, L →ₗ[S] M m` into `InverseLimitMod π`
(`\label{def:tw06-inverse-limit-mod}`). -/
def limitLift {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) {L : Type*} [AddCommMonoid L] [Module S L]
    (f : ∀ m : ℕ, L →ₗ[S] M m)
    (hf : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (π h).comp (f m') = f m) :
    L →ₗ[S] InverseLimitMod π where
  toFun z := ⟨fun m ↦ f m z, fun _ _ h ↦ LinearMap.congr_fun (hf h) z⟩
  map_add' z₁ z₂ := by
    ext m
    exact map_add (f m) z₁ z₂
  map_smul' s z := by
    ext m
    exact map_smul (f m) s z

/-- Projecting `limitLift` to level `m` recovers `f m` (`\label{def:tw06-inverse-limit-mod}`). -/
@[simp]
theorem limitProj_comp_limitLift {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) {L : Type*} [AddCommMonoid L] [Module S L]
    (f : ∀ m : ℕ, L →ₗ[S] M m)
    (hf : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (π h).comp (f m') = f m) (m : ℕ) :
    (limitProj π m).comp (limitLift π f hf) = f m :=
  rfl

/-- Uniqueness half of the universal property of `InverseLimitMod π`
(`\label{def:tw06-inverse-limit-mod}`). -/
theorem limitLift_unique {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) {L : Type*} [AddCommMonoid L] [Module S L]
    (f : ∀ m : ℕ, L →ₗ[S] M m)
    (hf : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (π h).comp (f m') = f m)
    (g : L →ₗ[S] InverseLimitMod π) (hg : ∀ m : ℕ, (limitProj π m).comp g = f m) :
    g = limitLift π f hf := by
  ext z m
  exact LinearMap.congr_fun (hg m) z

/-- Simultaneous stabilization set in a non-principal ultrafilter `U`: for any `m ≤ m'`, the set
of stages `N ≥ m'` at which both `x N m'` and `x N m` attain their `U`-limits belongs to `U`
(`\label{thm:tw06-ultrafilter-patching}`). -/
theorem mem_simultaneous_stabilize_of_le {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {M : ℕ → Type*} [∀ m, Finite (M m)]
    (x : ℕ → ∀ m : ℕ, M m) {m m' : ℕ} (_ : m ≤ m') :
    {N : ℕ | m' ≤ N ∧
      x N m' = ultrafilterStabilize U (fun k ↦ x k m') ∧
      x N m = ultrafilterStabilize U (fun k ↦ x k m)} ∈ U := by
  have htail : {N : ℕ | m' ≤ N} ∈ (U : Filter ℕ) :=
    mem_of_ge_of_isNonPrincipalUltrafilter hU m'
  have hm' : {N : ℕ | x N m' = ultrafilterStabilize U (fun k ↦ x k m')} ∈ (U : Filter ℕ) :=
    eventually_eq_ultrafilterStabilize U (fun k ↦ x k m')
  have hm : {N : ℕ | x N m = ultrafilterStabilize U (fun k ↦ x k m)} ∈ (U : Filter ℕ) :=
    eventually_eq_ultrafilterStabilize U (fun k ↦ x k m)
  exact Filter.inter_mem htail (Filter.inter_mem hm' hm)

/-- Non-emptiness of the simultaneous stabilization set
(`\label{thm:tw06-ultrafilter-patching}`). -/
theorem exists_stage_simultaneous_stabilize {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {M : ℕ → Type*} [∀ m, Finite (M m)]
    (x : ℕ → ∀ m : ℕ, M m) {m m' : ℕ} (h : m ≤ m') :
    ∃ N : ℕ, m' ≤ N ∧
      x N m' = ultrafilterStabilize U (fun k ↦ x k m') ∧
      x N m = ultrafilterStabilize U (fun k ↦ x k m) :=
  Filter.nonempty_of_mem (mem_simultaneous_stabilize_of_le hU x h)

/-- **Diamond–Fujiwara Ultrafilter Section Construction (`ultrafilterSection`)**
(`\label{thm:tw06-ultrafilter-patching}`): given stage-`N` approximations `x N m : M m` in finite
`S`-modules `M m` commuting with transitions `π h` up to stage `N` (`m ≤ m' ≤ N`), coordinatewise
stabilization along any non-principal ultrafilter `U` yields an element of `InverseLimitMod π`. -/
noncomputable def ultrafilterSection (U : Ultrafilter ℕ) (hU : IsNonPrincipalUltrafilter U)
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m) :
    InverseLimitMod π :=
  ⟨fun m ↦ ultrafilterStabilize U (fun N ↦ x N m), by
    intro m m' h
    obtain ⟨N, hm'N, hx', hx⟩ := exists_stage_simultaneous_stabilize hU x h
    dsimp only
    rw [← hx', ← hx]
    exact hcompat h hm'N⟩

/-- Coordinate formula for `ultrafilterSection` (`\label{thm:tw06-ultrafilter-patching}`). -/
theorem limitProj_ultrafilterSection (U : Ultrafilter ℕ) (hU : IsNonPrincipalUltrafilter U)
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m) (m : ℕ) :
    limitProj π m (ultrafilterSection U hU π x hcompat) =
      ultrafilterStabilize U (fun N ↦ x N m) :=
  rfl

/-- **Ultrafilter Compactness for Compatible Approximations**
(`\label{thm:tw06-ultrafilter-patching}`): packaging global compatibility and coordinatewise
ultrafilter stabilization of `ultrafilterSection`. -/
theorem ultrafilter_section_of_compatible_approximations (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U)
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m) :
    ∃ x_inf : InverseLimitMod π,
      ∀ m : ℕ, limitProj π m x_inf = ultrafilterStabilize U (fun N ↦ x N m) :=
  ⟨ultrafilterSection U hU π x hcompat, fun _ ↦ rfl⟩

/-- **Preservation of Fixed Base-Level Coinvariant Classes**
(`\label{thm:tw06-ultrafilter-patching}`): if the level-`0` approximations eventually equal a
fixed class `v₀ : M 0` for `N ≥ N₀`, then the patched section projects to `v₀` at level `0`. -/
theorem limitProj_zero_ultrafilterSection_of_atTop (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U)
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m)
    {v₀ : M 0} (hbase : ∃ N₀ : ℕ, ∀ N ≥ N₀, x N 0 = v₀) :
    limitProj π 0 (ultrafilterSection U hU π x hcompat) = v₀ := by
  rw [limitProj_ultrafilterSection, ultrafilterStabilize_congr_atTop hU hbase]
  exact ultrafilterStabilize_const U v₀

/-- **Non-Triviality of the Patched Module (`nontrivial_inverseLimitMod_of_base_approximations`)**
(`\label{thm:tw06-ultrafilter-patching}`): whenever stage-`N` approximations agree up to level `N`
and eventually lift a non-zero base class `v₀ ≠ 0` in `M 0`, `InverseLimitMod π` is nontrivial. -/
theorem nontrivial_inverseLimitMod_of_base_approximations
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m)
    {v₀ : M 0} (hv₀ : v₀ ≠ 0) (hbase : ∃ N₀ : ℕ, ∀ N ≥ N₀, x N 0 = v₀) :
    Nontrivial (InverseLimitMod π) := by
  obtain ⟨U, hU⟩ := exists_isNonPrincipalUltrafilter
  refine ⟨⟨ultrafilterSection U hU π x hcompat, 0, fun hEq ↦ ?_⟩⟩
  have hproj : limitProj π 0 (ultrafilterSection U hU π x hcompat) = limitProj π 0 0 :=
    congrArg (limitProj π 0) hEq
  rw [limitProj_zero_ultrafilterSection_of_atTop U hU π x hcompat hbase, map_zero] at hproj
  exact hv₀ hproj

/-- **Mittag–Leffler Surjectivity for Finite-Module Inverse Towers**
(`\label{cor:tw06-mittag-leffler-surjectivity}`): in any inverse tower of finite `S`-modules whose
transition maps `π h` compose functorially and are surjective, every canonical projection
`limitProj π m₀ : InverseLimitMod π →ₗ[S] M m₀` is surjective. -/
theorem surjective_limitProj_of_surjective_transitions
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m)
    (h_comp : ∀ ⦃m₁ m₂ m₃ : ℕ⦄ (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    (hsurj : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Function.Surjective (π h)) (m₀ : ℕ) :
    Function.Surjective (limitProj π m₀) := by
  intro y
  obtain ⟨U, hU⟩ := exists_isNonPrincipalUltrafilter
  let x : ℕ → ∀ m : ℕ, M m := fun N m ↦
    if hmN : m ≤ N then
      if hm₀N : m₀ ≤ N then π hmN (hsurj hm₀N y).choose else 0
    else 0
  have hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m := by
    intro N m m' h hm'N
    have hmN : m ≤ N := h.trans hm'N
    simp only [x, hm'N, hmN, ↓reduceDIte]
    split_ifs with hm₀N
    · exact LinearMap.congr_fun (h_comp h hm'N) (hsurj hm₀N y).choose
    · exact map_zero (π h)
  refine ⟨ultrafilterSection U hU π x hcompat, ?_⟩
  rw [limitProj_ultrafilterSection]
  have hAtTop : ∃ N₀ : ℕ, ∀ N ≥ N₀, x N m₀ = y := by
    refine ⟨m₀, fun N hN ↦ ?_⟩
    simp only [x, hN, ↓reduceDIte]
    exact (hsurj hN y).choose_spec
  rw [ultrafilterStabilize_congr_atTop hU hAtTop]
  exact ultrafilterStabilize_const U y

/-- One-step surjectivity propagation along `ℕ` (`\label{cor:tw06-mittag-leffler-surjectivity}`). -/
theorem surjective_transitions_of_succ
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m)
    (h_id : ∀ m : ℕ, π (le_refl m) = LinearMap.id)
    (h_comp : ∀ ⦃m₁ m₂ m₃ : ℕ⦄ (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    (hsucc : ∀ m : ℕ, Function.Surjective (π (Nat.le_succ m))) :
    ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Function.Surjective (π h) := by
  intro m m' h
  induction m', h using Nat.le_induction with
  | base =>
    rw [h_id m]
    exact Function.surjective_id
  | succ k hmk ih =>
    have hEq : π (Nat.le_succ_of_le hmk) = (π hmk).comp (π (Nat.le_succ k)) :=
      (h_comp hmk (Nat.le_succ k)).symm
    rw [hEq, LinearMap.coe_comp]
    exact ih.comp (hsucc k)

/-- One-step Mittag–Leffler surjectivity corollary
(`\label{cor:tw06-mittag-leffler-surjectivity}`). -/
theorem surjective_limitProj_of_surjective_succ
    {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)] [∀ m, Finite (M m)]
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m)
    (h_id : ∀ m : ℕ, π (le_refl m) = LinearMap.id)
    (h_comp : ∀ ⦃m₁ m₂ m₃ : ℕ⦄ (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    (hsucc : ∀ m : ℕ, Function.Surjective (π (Nat.le_succ m))) (m₀ : ℕ) :
    Function.Surjective (limitProj π m₀) :=
  surjective_limitProj_of_surjective_transitions π h_comp
    (surjective_transitions_of_succ π h_id h_comp hsucc) m₀

end InverseLimitMod

/-! ### 4. Inverse-Limit Rings & Ultrafilter Patching of Ring Homomorphisms and Module Actions -/

/-- The **patched inverse-limit ring** $\varprojlim_m R_m$ of an inverse tower of rings
`R : ℕ → Type*` connected by transition ring homomorphisms
`ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m` (`\label{def:tw06-inverse-limit-ring}`). -/
def InverseLimitRing {R : ℕ → Type*} [∀ m, Ring (R m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) : Type _ :=
  { r : ∀ m : ℕ, R m // ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), ρ h (r m') = r m }

namespace InverseLimitRing

section Ring

variable {R : ℕ → Type*} [∀ m, Ring (R m)] {ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m}

instance instCoeFun : CoeFun (InverseLimitRing ρ) (fun _ ↦ ∀ m : ℕ, R m) := ⟨Subtype.val⟩

/-- Coordinatewise extensionality for `InverseLimitRing ρ`. -/
@[ext]
theorem ext {r₁ r₂ : InverseLimitRing ρ} (h : ∀ m : ℕ, r₁ m = r₂ m) : r₁ = r₂ :=
  Subtype.ext (funext h)

/-- Transition coherence of an element of `InverseLimitRing ρ`. -/
@[simp]
theorem map_transition (r : InverseLimitRing ρ) {m m' : ℕ} (h : m ≤ m') : ρ h (r m') = r m :=
  r.2 h

instance instZero : Zero (InverseLimitRing ρ) := ⟨⟨0, fun _ _ h ↦ map_zero (ρ h)⟩⟩

instance instOne : One (InverseLimitRing ρ) := ⟨⟨1, fun _ _ h ↦ map_one (ρ h)⟩⟩

instance instAdd : Add (InverseLimitRing ρ) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, fun _ _ h ↦ by simp [x.2 h, y.2 h]⟩⟩

instance instMul : Mul (InverseLimitRing ρ) :=
  ⟨fun x y ↦ ⟨x.1 * y.1, fun _ _ h ↦ by simp [x.2 h, y.2 h]⟩⟩

instance instNeg : Neg (InverseLimitRing ρ) := ⟨fun x ↦ ⟨-x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

instance instSub : Sub (InverseLimitRing ρ) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, fun _ _ h ↦ by simp [x.2 h, y.2 h]⟩⟩

instance instSMulNat : SMul ℕ (InverseLimitRing ρ) :=
  ⟨fun n x ↦ ⟨n • x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

instance instSMulInt : SMul ℤ (InverseLimitRing ρ) :=
  ⟨fun z x ↦ ⟨z • x.1, fun _ _ h ↦ by simp [x.2 h]⟩⟩

instance instPowNat : Pow (InverseLimitRing ρ) ℕ :=
  ⟨fun x n ↦ ⟨x.1 ^ n, fun _ _ h ↦ by simp [x.2 h]⟩⟩

instance instNatCast : NatCast (InverseLimitRing ρ) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ by simp⟩⟩

instance instIntCast : IntCast (InverseLimitRing ρ) := ⟨fun z ↦ ⟨z, fun _ _ _ ↦ by simp⟩⟩

@[simp] theorem zero_apply (m : ℕ) : (0 : InverseLimitRing ρ) m = 0 := rfl

@[simp] theorem one_apply (m : ℕ) : (1 : InverseLimitRing ρ) m = 1 := rfl

@[simp] theorem add_apply (r₁ r₂ : InverseLimitRing ρ) (m : ℕ) : (r₁ + r₂) m = r₁ m + r₂ m := rfl

@[simp] theorem mul_apply (r₁ r₂ : InverseLimitRing ρ) (m : ℕ) : (r₁ * r₂) m = r₁ m * r₂ m := rfl

instance instRing : Ring (InverseLimitRing ρ) :=
  Subtype.val_injective.ring Subtype.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance instInhabited : Inhabited (InverseLimitRing ρ) := ⟨0⟩

end Ring

instance instCommRing {R : ℕ → Type*} [∀ m, CommRing (R m)]
    {ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m} :
    CommRing (InverseLimitRing ρ) :=
  { InverseLimitRing.instRing with mul_comm := fun x y ↦ Subtype.ext (mul_comm x.1 y.1) }

end InverseLimitRing

/-- Canonical level-`m` ring projection `ringLimitProj ρ m : InverseLimitRing ρ →+* R m`
(`\label{def:tw06-inverse-limit-ring}`). -/
def ringLimitProj {R : ℕ → Type*} [∀ m, Ring (R m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) (m : ℕ) :
    InverseLimitRing ρ →+* R m where
  toFun r := r m
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `ringLimitProj` (`\label{def:tw06-inverse-limit-ring}`). -/
@[simp]
theorem ringLimitProj_apply {R : ℕ → Type*} [∀ m, Ring (R m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) (m : ℕ) (r : InverseLimitRing ρ) :
    ringLimitProj ρ m r = r m :=
  rfl

/-- Universal lift of a compatible cone of ring homomorphisms into `InverseLimitRing ρ`
(`\label{def:tw06-inverse-limit-ring}`). -/
def ringLimitLift {R : ℕ → Type*} [∀ m, Ring (R m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) {A : Type*} [Ring A] (f : ∀ m : ℕ, A →+* R m)
    (hf : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (ρ h).comp (f m') = f m) :
    A →+* InverseLimitRing ρ where
  toFun a := ⟨fun m ↦ f m a, fun _ _ h ↦ RingHom.congr_fun (hf h) a⟩
  map_one' := Subtype.ext (funext fun m ↦ map_one (f m))
  map_mul' a b := Subtype.ext (funext fun m ↦ map_mul (f m) a b)
  map_zero' := Subtype.ext (funext fun m ↦ map_zero (f m))
  map_add' a b := Subtype.ext (funext fun m ↦ map_add (f m) a b)

/-- Pointwise evaluation commutes with `ultrafilterStabilize` on finite function spaces
`α → β` (`\label{thm:tw06-patched-module-action}`). -/
theorem ultrafilterStabilize_fun_apply (U : Ultrafilter ℕ) {α β : Type*} [Finite α] [Finite β]
    (F : ℕ → α → β) (a : α) :
    ultrafilterStabilize U F a = ultrafilterStabilize U (fun N ↦ F N a) :=
  (ultrafilterStabilize_comp U (fun g : α → β ↦ g a) F).symm

/-- **Ultrafilter Patching of Stage-`N` Ring Homomorphisms (`ultrafilterPatchedRingHom`)**
(`\label{thm:tw06-patched-module-action}`): given rings `R m`, finite quotient rings `T m`, and
maps `φ N m : R m → T m` that are ring homomorphisms for `m ≤ N` and commute with transitions for
`m ≤ m' ≤ N`, stabilization along `U` induces `InverseLimitRing ρ →+* InverseLimitRing τ`. -/
noncomputable def ultrafilterPatchedRingHom (U : Ultrafilter ℕ) (hU : IsNonPrincipalUltrafilter U)
    {R T : ℕ → Type*} [∀ m, Ring (R m)] [∀ m, Ring (T m)] [∀ m, Finite (T m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) (τ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → T m' →+* T m)
    (φ : ℕ → ∀ m : ℕ, R m → T m)
    (h_one : ∀ ⦃N m : ℕ⦄, m ≤ N → φ N m 1 = 1)
    (h_mul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ r₁ r₂ : R m, φ N m (r₁ * r₂) = φ N m r₁ * φ N m r₂)
    (h_zero : ∀ ⦃N m : ℕ⦄, m ≤ N → φ N m 0 = 0)
    (h_add : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ r₁ r₂ : R m, φ N m (r₁ + r₂) = φ N m r₁ + φ N m r₂)
    (h_comm : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ r' : R m',
      τ h (φ N m' r') = φ N m (ρ h r')) :
    InverseLimitRing ρ →+* InverseLimitRing τ where
  toFun r :=
    ⟨fun m ↦ ultrafilterStabilize U (fun N ↦ φ N m (r m)), by
      intro m m' h
      dsimp only
      rw [← ultrafilterStabilize_comp U (τ h) (fun N ↦ φ N m' (r m'))]
      refine ultrafilterStabilize_congr_atTop hU ⟨m', fun N hm'N ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [h_comm h hm'N (r m'), r.2 h]⟩
  map_one' := by
    ext m
    change ultrafilterStabilize U (fun N ↦ φ N m 1) = 1
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_one hmN⟩]
    exact ultrafilterStabilize_const U 1
  map_mul' r₁ r₂ := by
    ext m
    change ultrafilterStabilize U (fun N ↦ φ N m (r₁ m * r₂ m)) =
      ultrafilterStabilize U (fun N ↦ φ N m (r₁ m)) *
        ultrafilterStabilize U (fun N ↦ φ N m (r₂ m))
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_mul hmN (r₁ m) (r₂ m)⟩]
    exact ultrafilterStabilize_mul U _ _
  map_zero' := by
    ext m
    change ultrafilterStabilize U (fun N ↦ φ N m 0) = 0
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_zero hmN⟩]
    exact ultrafilterStabilize_const U 0
  map_add' r₁ r₂ := by
    ext m
    change ultrafilterStabilize U (fun N ↦ φ N m (r₁ m + r₂ m)) =
      ultrafilterStabilize U (fun N ↦ φ N m (r₁ m)) +
        ultrafilterStabilize U (fun N ↦ φ N m (r₂ m))
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_add hmN (r₁ m) (r₂ m)⟩]
    exact ultrafilterStabilize_add U _ _

/-- Coordinate formula for `ultrafilterPatchedRingHom`
(`\label{thm:tw06-patched-module-action}`). -/
theorem ringLimitProj_ultrafilterPatchedRingHom (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U)
    {R T : ℕ → Type*} [∀ m, Ring (R m)] [∀ m, Ring (T m)] [∀ m, Finite (T m)]
    {ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m} {τ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → T m' →+* T m}
    (φ : ℕ → ∀ m : ℕ, R m → T m)
    (h_one : ∀ ⦃N m : ℕ⦄, m ≤ N → φ N m 1 = 1)
    (h_mul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ r₁ r₂ : R m, φ N m (r₁ * r₂) = φ N m r₁ * φ N m r₂)
    (h_zero : ∀ ⦃N m : ℕ⦄, m ≤ N → φ N m 0 = 0)
    (h_add : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ r₁ r₂ : R m, φ N m (r₁ + r₂) = φ N m r₁ + φ N m r₂)
    (h_comm : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ r' : R m',
      τ h (φ N m' r') = φ N m (ρ h r'))
    (r : InverseLimitRing ρ) (m : ℕ) :
    ringLimitProj τ m
      (ultrafilterPatchedRingHom U hU ρ τ φ h_one h_mul h_zero h_add h_comm r) =
      ultrafilterStabilize U (fun N ↦ φ N m (r m)) :=
  rfl

/-- Level-`m` ultrafilter stabilization of a stage-`N` bilinear action family
`α N m : R m → M m → M m` inside the finite function space `R m → M m → M m`
(`\label{thm:tw06-patched-module-action}`). -/
noncomputable def ultrafilterStabilizeAction (U : Ultrafilter ℕ)
    {R M : ℕ → Type*} [∀ m, Finite (R m)] [∀ m, Finite (M m)]
    (α : ℕ → ∀ m : ℕ, R m → M m → M m) (m : ℕ) : R m → M m → M m :=
  ultrafilterStabilize U (fun N ↦ α N m)

/-- Pointwise evaluation of `ultrafilterStabilizeAction`
(`\label{thm:tw06-patched-module-action}`). -/
theorem ultrafilterStabilizeAction_apply (U : Ultrafilter ℕ)
    {R M : ℕ → Type*} [∀ m, Finite (R m)] [∀ m, Finite (M m)]
    (α : ℕ → ∀ m : ℕ, R m → M m → M m) (m : ℕ) (r : R m) (v : M m) :
    ultrafilterStabilizeAction U α m r v = ultrafilterStabilize U (fun N ↦ α N m r v) := by
  rw [ultrafilterStabilizeAction, ultrafilterStabilize_fun_apply, ultrafilterStabilize_fun_apply]

/-- Level compatibility of `ultrafilterStabilizeAction` across transitions `ρ h` and `π h` when
stage-`N` compatibility holds for `m ≤ m' ≤ N` (`\label{thm:tw06-patched-module-action}`). -/
theorem ultrafilterStabilizeAction_transition {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) {S : Type*} [Semiring S]
    {R M : ℕ → Type*} [∀ m, Ring (R m)] [∀ m, AddCommMonoid (M m)] [∀ m, Module S (M m)]
    [∀ m, Finite (R m)] [∀ m, Finite (M m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m)
    (α : ℕ → ∀ m : ℕ, R m → M m → M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ (r' : R m') (v' : M m'),
      π h (α N m' r' v') = α N m (ρ h r') (π h v'))
    {m m' : ℕ} (h : m ≤ m') (r' : R m') (v' : M m') :
    π h (ultrafilterStabilizeAction U α m' r' v') =
      ultrafilterStabilizeAction U α m (ρ h r') (π h v') := by
  rw [ultrafilterStabilizeAction_apply, ultrafilterStabilizeAction_apply]
  rw [← ultrafilterStabilize_comp U (π h) (fun N ↦ α N m' r' v')]
  exact ultrafilterStabilize_congr_atTop hU ⟨m', fun N hm'N ↦ hcompat h hm'N r' v'⟩

/-- **Ultrafilter Patching of Bilinear Module Actions (`ultrafilterPatchedEndRingHom`)**
(`\label{thm:tw06-patched-module-action}`): if at each stage `N` and finite level `m`, maps
`α N m : R m → M m → M m` satisfy the `R m`-module and `S`-linearity axioms for `m ≤ N` and
commute with `ρ` and `π` for `m ≤ m' ≤ N`, then `ultrafilterStabilizeAction U α` assembles into a
canonical ring homomorphism `InverseLimitRing ρ →+* Module.End S (InverseLimitMod π)`. -/
noncomputable def ultrafilterPatchedEndRingHom (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U) {S : Type*} [Semiring S]
    {R M : ℕ → Type*} [∀ m, Ring (R m)] [∀ m, AddCommGroup (M m)] [∀ m, Module S (M m)]
    [∀ m, Finite (R m)] [∀ m, Finite (M m)]
    (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m) (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m)
    (α : ℕ → ∀ m : ℕ, R m → M m → M m)
    (h_one : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ v : M m, α N m 1 v = v)
    (h_mul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r₁ r₂ : R m) (v : M m),
      α N m (r₁ * r₂) v = α N m r₁ (α N m r₂ v))
    (h_add_left : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r₁ r₂ : R m) (v : M m),
      α N m (r₁ + r₂) v = α N m r₁ v + α N m r₂ v)
    (h_add_right : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r : R m) (v₁ v₂ : M m),
      α N m r (v₁ + v₂) = α N m r v₁ + α N m r v₂)
    (h_smul_comm : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (s : S) (r : R m) (v : M m),
      α N m r (s • v) = s • α N m r v)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ (r' : R m') (v' : M m'),
      π h (α N m' r' v') = α N m (ρ h r') (π h v')) :
    InverseLimitRing ρ →+* Module.End S (InverseLimitMod π) where
  toFun r :=
    { toFun := fun x ↦
        ⟨fun m ↦ ultrafilterStabilizeAction U α m (r m) (x m), by
          intro m m' h
          dsimp only
          rw [ultrafilterStabilizeAction_transition hU ρ π α hcompat h (r m') (x m')]
          rw [r.2 h, x.2 h]⟩
      map_add' := fun x₁ x₂ ↦ by
        ext m
        change ultrafilterStabilizeAction U α m (r m) (x₁ m + x₂ m) =
          ultrafilterStabilizeAction U α m (r m) (x₁ m) +
            ultrafilterStabilizeAction U α m (r m) (x₂ m)
        simp only [ultrafilterStabilizeAction_apply]
        rw [ultrafilterStabilize_congr_atTop hU
          ⟨m, fun N hmN ↦ h_add_right hmN (r m) (x₁ m) (x₂ m)⟩]
        exact ultrafilterStabilize_add U _ _
      map_smul' := fun s x ↦ by
        ext m
        change ultrafilterStabilizeAction U α m (r m) (s • x m) =
          s • ultrafilterStabilizeAction U α m (r m) (x m)
        simp only [ultrafilterStabilizeAction_apply]
        rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_smul_comm hmN s (r m) (x m)⟩]
        exact ultrafilterStabilize_const_smul U s _ }
  map_one' := by
    ext x m
    change ultrafilterStabilizeAction U α m 1 (x m) = x m
    rw [ultrafilterStabilizeAction_apply]
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_one hmN (x m)⟩]
    exact ultrafilterStabilize_const U (x m)
  map_mul' r₁ r₂ := by
    ext x m
    change ultrafilterStabilizeAction U α m (r₁ m * r₂ m) (x m) =
      ultrafilterStabilizeAction U α m (r₁ m) (ultrafilterStabilizeAction U α m (r₂ m) (x m))
    rw [ultrafilterStabilizeAction_apply]
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_mul hmN (r₁ m) (r₂ m) (x m)⟩]
    have hcur := ultrafilterStabilize_comp₂ U (fun (f : M m → M m) (v : M m) ↦ f v)
      (fun N ↦ α N m (r₁ m)) (fun N ↦ α N m (r₂ m) (x m))
    rw [hcur, ← ultrafilterStabilizeAction_apply]
    rw [ultrafilterStabilize_fun_apply, ← ultrafilterStabilizeAction_apply]
  map_zero' := by
    ext x m
    change ultrafilterStabilizeAction U α m 0 (x m) = 0
    rw [ultrafilterStabilizeAction_apply]
    have h0 : ∃ N₀ : ℕ, ∀ N ≥ N₀, α N m 0 (x m) = 0 := by
      refine ⟨m, fun N hmN ↦ add_left_cancel (a := α N m 0 (x m)) ?_⟩
      rw [← h_add_left hmN 0 0 (x m), zero_add, add_zero]
    rw [ultrafilterStabilize_congr_atTop hU h0]
    exact ultrafilterStabilize_const U 0
  map_add' r₁ r₂ := by
    ext x m
    change ultrafilterStabilizeAction U α m (r₁ m + r₂ m) (x m) =
      ultrafilterStabilizeAction U α m (r₁ m) (x m) +
        ultrafilterStabilizeAction U α m (r₂ m) (x m)
    simp only [ultrafilterStabilizeAction_apply]
    rw [ultrafilterStabilize_congr_atTop hU ⟨m, fun N hmN ↦ h_add_left hmN (r₁ m) (r₂ m) (x m)⟩]
    exact ultrafilterStabilize_add U _ _

/-- Coordinate evaluation of `ultrafilterPatchedEndRingHom`
(`\label{thm:tw06-patched-module-action}`). -/
theorem limitProj_ultrafilterPatchedEndRingHom (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U) {S : Type*} [Semiring S]
    {R M : ℕ → Type*} [∀ m, Ring (R m)] [∀ m, AddCommGroup (M m)] [∀ m, Module S (M m)]
    [∀ m, Finite (R m)] [∀ m, Finite (M m)]
    {ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m} {π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m}
    (α : ℕ → ∀ m : ℕ, R m → M m → M m)
    (h_one : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ v : M m, α N m 1 v = v)
    (h_mul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r₁ r₂ : R m) (v : M m),
      α N m (r₁ * r₂) v = α N m r₁ (α N m r₂ v))
    (h_add_left : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r₁ r₂ : R m) (v : M m),
      α N m (r₁ + r₂) v = α N m r₁ v + α N m r₂ v)
    (h_add_right : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r : R m) (v₁ v₂ : M m),
      α N m r (v₁ + v₂) = α N m r v₁ + α N m r v₂)
    (h_smul_comm : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (s : S) (r : R m) (v : M m),
      α N m r (s • v) = s • α N m r v)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ (r' : R m') (v' : M m'),
      π h (α N m' r' v') = α N m (ρ h r') (π h v'))
    (r : InverseLimitRing ρ) (x : InverseLimitMod π) (m : ℕ) :
    limitProj π m
      (ultrafilterPatchedEndRingHom U hU ρ π α h_one h_mul h_add_left h_add_right
        h_smul_comm hcompat r x) =
      ultrafilterStabilizeAction U α m (r m) (x m) :=
  rfl

/-! ### 5. Concrete Unconditional Witnesses & Sharpness Counterexamples -/

/-- Transition ring homomorphism `ZMod (p ^ (m' + 1)) →+* ZMod (p ^ (m + 1))` for `m ≤ m'` in the
`p`-adic quotient tower (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def zmodPowRingTransition (p : ℕ) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    ZMod (p ^ (m' + 1)) →+* ZMod (p ^ (m + 1)) :=
  ZMod.castHom (Nat.pow_dvd_pow p (Nat.add_le_add_right h 1)) (ZMod (p ^ (m + 1)))

/-- Transition `ℤ`-linear map `ZMod (p ^ (m' + 1)) →ₗ[ℤ] ZMod (p ^ (m + 1))` for `m ≤ m'` in the
`p`-adic quotient tower (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def zmodPowLinearTransition (p : ℕ) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    ZMod (p ^ (m' + 1)) →ₗ[ℤ] ZMod (p ^ (m + 1)) :=
  (zmodPowRingTransition p h).toAddMonoidHom.toIntLinearMap

/-- Reflexivity of `zmodPowLinearTransition` (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
@[simp]
theorem zmodPowLinearTransition_refl (p m : ℕ) :
    zmodPowLinearTransition p (le_refl m) = LinearMap.id := by
  ext x
  simp [zmodPowLinearTransition, zmodPowRingTransition]

/-- Composition law of `zmodPowLinearTransition`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem zmodPowLinearTransition_comp (p : ℕ) {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (zmodPowLinearTransition p h₁₂).comp (zmodPowLinearTransition p h₂₃) =
      zmodPowLinearTransition p (h₁₂.trans h₂₃) := by
  ext x
  have hcomp :=
    ZMod.castHom_comp
      (Nat.pow_dvd_pow p (Nat.add_le_add_right h₁₂ 1))
      (Nat.pow_dvd_pow p (Nat.add_le_add_right h₂₃ 1))
  exact RingHom.congr_fun hcomp x

/-- Surjectivity of every `p`-adic quotient transition map `zmodPowLinearTransition p h`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem zmodPowLinearTransition_surjective (p : ℕ) {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (zmodPowLinearTransition p h) :=
  ZMod.castHom_surjective (Nat.pow_dvd_pow p (Nat.add_le_add_right h 1))

/-- Canonical non-zero compatible unit section `m ↦ 1` in `InverseLimitMod`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def zmodPowUnitSection (p : ℕ) : InverseLimitMod (zmodPowLinearTransition p) :=
  ⟨fun _ ↦ 1, fun _ _ h ↦ map_one (zmodPowRingTransition p h)⟩

/-- Coordinate evaluation of `zmodPowUnitSection`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
@[simp]
theorem zmodPowUnitSection_apply (p m : ℕ) :
    zmodPowUnitSection p m = (1 : ZMod (p ^ (m + 1))) :=
  rfl

/-- Concrete integer-embedding cone into `InverseLimitRing (zmodPowRingTransition p)`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def intToZModPowLimitRing (p : ℕ) : ℤ →+* InverseLimitRing (zmodPowRingTransition p) :=
  ringLimitLift (zmodPowRingTransition p)
    (fun m ↦ Int.castRingHom (ZMod (p ^ (m + 1))))
    (fun _ _ _ ↦ by
      ext z
      simp [zmodPowRingTransition])

/-- Concrete `ℤ`-linear lift into `InverseLimitMod (zmodPowLinearTransition p)`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def intToZModPowLimitMod (p : ℕ) : ℤ →ₗ[ℤ] InverseLimitMod (zmodPowLinearTransition p) :=
  limitLift (zmodPowLinearTransition p)
    (fun m ↦ (Int.castRingHom (ZMod (p ^ (m + 1)))).toAddMonoidHom.toIntLinearMap)
    (fun _ _ h ↦ by
      ext
      dsimp [zmodPowLinearTransition]
      exact map_intCast (zmodPowRingTransition p h) 1)

/-- Concrete `p = 3` witness: `zmodPowUnitSection 3` is non-zero and `limitProj` is surjective at
every level `m₀` (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem zmodPow_three_nontrivial_and_surjective (m₀ : ℕ) :
    zmodPowUnitSection 3 ≠ 0 ∧
      Function.Surjective (limitProj (zmodPowLinearTransition 3) m₀) := by
  constructor
  · intro hEq
    have h0 : (1 : ZMod (3 ^ (0 + 1))) = 0 :=
      congrArg (limitProj (zmodPowLinearTransition 3) 0) hEq
    exact (by decide : (1 : ZMod (3 ^ (0 + 1))) ≠ 0) h0
  · exact surjective_limitProj_of_surjective_transitions
      (zmodPowLinearTransition 3)
      (fun _ _ _ h₁₂ h₂₃ ↦ zmodPowLinearTransition_comp 3 h₁₂ h₂₃)
      (fun _ _ h ↦ zmodPowLinearTransition_surjective 3 h) m₀

/-- Concrete `p = 5` witness: `zmodPowUnitSection 5` is non-zero and `limitProj` is surjective at
every level `m₀` (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem zmodPow_five_nontrivial_and_surjective (m₀ : ℕ) :
    zmodPowUnitSection 5 ≠ 0 ∧
      Function.Surjective (limitProj (zmodPowLinearTransition 5) m₀) := by
  constructor
  · intro hEq
    have h0 : (1 : ZMod (5 ^ (0 + 1))) = 0 :=
      congrArg (limitProj (zmodPowLinearTransition 5) 0) hEq
    exact (by decide : (1 : ZMod (5 ^ (0 + 1))) ≠ 0) h0
  · exact surjective_limitProj_of_surjective_transitions
      (zmodPowLinearTransition 5)
      (fun _ _ _ h₁₂ h₂₃ ↦ zmodPowLinearTransition_comp 5 h₁₂ h₂₃)
      (fun _ _ h ↦ zmodPowLinearTransition_surjective 5 h) m₀

/-- Stage-`N`-truncated ring map on `ZMod (p ^ (m + 1))` (identity for `m ≤ N`, zero for `N < m`)
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def zmodPowTruncatedRingMap (p N m : ℕ) (r : ZMod (p ^ (m + 1))) : ZMod (p ^ (m + 1)) :=
  if m ≤ N then r else 0

/-- Concrete patched ring endomorphism on `InverseLimitRing (zmodPowRingTransition p)` for `p ≠ 0`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def zmodPowPatchedIdRingHom (p : ℕ) [NeZero p] :
    InverseLimitRing (zmodPowRingTransition p) →+*
      InverseLimitRing (zmodPowRingTransition p) :=
  ultrafilterPatchedRingHom
    defaultNonPrincipalUltrafilter
    isNonPrincipalUltrafilter_defaultNonPrincipalUltrafilter
    (zmodPowRingTransition p) (zmodPowRingTransition p) (zmodPowTruncatedRingMap p)
    (fun _ _ hmN ↦ by simp [zmodPowTruncatedRingMap, hmN])
    (fun _ _ hmN r₁ r₂ ↦ by simp [zmodPowTruncatedRingMap, hmN])
    (fun _ _ hmN ↦ by simp [zmodPowTruncatedRingMap, hmN])
    (fun _ _ hmN r₁ r₂ ↦ by simp [zmodPowTruncatedRingMap, hmN])
    (fun _ _ _ h hm'N r' ↦ by
      have hmN : _ ≤ _ := h.trans hm'N
      simp [zmodPowTruncatedRingMap, hm'N, hmN])

/-- Concrete `p = 3` producer of `zmodPowPatchedIdRingHom`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def zmodPowThreePatchedIdRingHom :
    InverseLimitRing (zmodPowRingTransition 3) →+*
      InverseLimitRing (zmodPowRingTransition 3) :=
  zmodPowPatchedIdRingHom 3

/-- Concrete `p = 5` producer of `zmodPowPatchedIdRingHom`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def zmodPowFivePatchedIdRingHom :
    InverseLimitRing (zmodPowRingTransition 5) →+*
      InverseLimitRing (zmodPowRingTransition 5) :=
  zmodPowPatchedIdRingHom 5

/-- Stage-`N`-truncated multiplication action on `ZMod (p ^ (m + 1))`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def zmodPowTruncatedMulAction (p N m : ℕ) (r v : ZMod (p ^ (m + 1))) : ZMod (p ^ (m + 1)) :=
  if m ≤ N then r * v else 0

/-- Concrete patched module-action homomorphism on `ZMod (p ^ (m + 1))` for `p ≠ 0`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def zmodPowPatchedMulEndHom (p : ℕ) [NeZero p] :
    InverseLimitRing (zmodPowRingTransition p) →+*
      Module.End ℤ (InverseLimitMod (zmodPowLinearTransition p)) :=
  ultrafilterPatchedEndRingHom
    (Filter.hyperfilter ℕ)
    isNonPrincipalUltrafilter_hyperfilter
    (zmodPowRingTransition p) (zmodPowLinearTransition p) (zmodPowTruncatedMulAction p)
    (fun _ _ hmN v ↦ by simp [zmodPowTruncatedMulAction, hmN])
    (fun _ _ hmN r₁ r₂ v ↦ by simp [zmodPowTruncatedMulAction, hmN, mul_assoc])
    (fun _ _ hmN r₁ r₂ v ↦ by simp [zmodPowTruncatedMulAction, hmN, add_mul])
    (fun _ _ hmN r v₁ v₂ ↦ by simp [zmodPowTruncatedMulAction, hmN, mul_add])
    (fun _ _ hmN s r v ↦ by
      simp only [zmodPowTruncatedMulAction, hmN, ↓reduceIte, zsmul_eq_mul]
      exact mul_left_comm r (s : ZMod (p ^ (_ + 1))) v)
    (fun _ _ _ h hm'N r' v' ↦ by
      have hmN : _ ≤ _ := h.trans hm'N
      simp [zmodPowTruncatedMulAction, hm'N, hmN, zmodPowLinearTransition])

/-- Concrete `p = 3` producer of `ultrafilterPatchedEndRingHom`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def zmodPowThreePatchedMulEndHom :
    InverseLimitRing (zmodPowRingTransition 3) →+*
      Module.End ℤ (InverseLimitMod (zmodPowLinearTransition 3)) :=
  zmodPowPatchedMulEndHom 3

/-- Concrete `p = 5` producer of `ultrafilterPatchedEndRingHom`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def zmodPowFivePatchedMulEndHom :
    InverseLimitRing (zmodPowRingTransition 5) →+*
      Module.End ℤ (InverseLimitMod (zmodPowLinearTransition 5)) :=
  zmodPowPatchedMulEndHom 5

/-- Alternating parity sequence `N ↦ (N % 2 : ZMod 2)` modeling stage-`N` quotient oscillation
prior to choosing an ultrafilter (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def alternatingZModTwo (N : ℕ) : ZMod 2 :=
  ((N % 2 : ℕ) : ZMod 2)

/-- Every ultrafilter `U` on `ℕ` stabilizes `alternatingZModTwo` to either `0` or `1`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem ultrafilterStabilize_alternatingZModTwo_eq_zero_or_one (U : Ultrafilter ℕ) :
    ultrafilterStabilize U alternatingZModTwo = 0 ∨
      ultrafilterStabilize U alternatingZModTwo = 1 := by
  have hval : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact hval (ultrafilterStabilize U alternatingZModTwo)

/-- Characterization of `ultrafilterStabilize U alternatingZModTwo = 0` via the even-index set
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem ultrafilterStabilize_alternatingZModTwo_eq_zero_iff (U : Ultrafilter ℕ) :
    ultrafilterStabilize U alternatingZModTwo = 0 ↔
      {N : ℕ | N % 2 = 0} ∈ (U : Filter ℕ) := by
  rw [ultrafilterStabilize_eq_iff]
  suffices hset : {N : ℕ | alternatingZModTwo N = 0} = {N : ℕ | N % 2 = 0} by
    rw [hset]
  ext N
  dsimp only [alternatingZModTwo]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
  · rw [h0]
    decide
  · rw [h1]
    decide

/-- Unlike ultrafilters, the bare Fréchet filter `Filter.atTop` does **not** stabilize
`alternatingZModTwo` to any single value in `ZMod 2`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem not_exists_eventually_eq_atTop_alternatingZModTwo :
    ¬ ∃ a : ZMod 2, {N : ℕ | alternatingZModTwo N = a} ∈ (Filter.atTop : Filter ℕ) := by
  rintro ⟨a, ha⟩
  rw [Filter.mem_atTop_sets] at ha
  obtain ⟨N₀, hN₀⟩ := ha
  have h₀ : alternatingZModTwo (2 * N₀) = a := hN₀ (2 * N₀) (by omega)
  have h₁ : alternatingZModTwo (2 * N₀ + 1) = a := hN₀ (2 * N₀ + 1) (by omega)
  have hev : alternatingZModTwo (2 * N₀) = 0 := by simp [alternatingZModTwo]
  have hodd : alternatingZModTwo (2 * N₀ + 1) = 1 := by
    have hm : (2 * N₀ + 1) % 2 = 1 := by omega
    simp [alternatingZModTwo, hm]
  have h01 : (0 : ZMod 2) = 1 := by rw [← hev, h₀, ← h₁, hodd]
  exact (by decide : (0 : ZMod 2) ≠ 1) h01

/-- Identity transition family on the constant finite module tower `m ↦ ZMod 2`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def constZModTwoTransition ⦃m m' : ℕ⦄ (_ : m ≤ m') : ZMod 2 →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.id

/-- Level-`N`-truncated diagonal approximation `x_{N, m} = 1` for `m ≤ N` and `0` for `m > N` in
`ZMod 2`, modeling Taylor–Wiles quotient classes defined only up to congruence depth `N`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
def truncatedDiagApprox (N m : ℕ) : ZMod 2 :=
  if m ≤ N then 1 else 0

/-- Evaluation of `truncatedDiagApprox` for `m ≤ N`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
@[simp]
theorem truncatedDiagApprox_of_le {N m : ℕ} (h : m ≤ N) :
    truncatedDiagApprox N m = 1 := by
  simp [truncatedDiagApprox, h]

/-- At every finite stage `N`, `truncatedDiagApprox N m` vanishes for all `m > N`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
@[simp]
theorem truncatedDiagApprox_of_lt {N m : ℕ} (h : N < m) :
    truncatedDiagApprox N m = 0 := by
  have hnot : ¬ m ≤ N := Nat.not_le_of_gt h
  simp [truncatedDiagApprox, hnot]

/-- `truncatedDiagApprox` satisfies transition compatibility up to congruence depth `N`
(`m ≤ m' ≤ N`) (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem truncatedDiagApprox_compat_le ⦃N m m' : ℕ⦄ (h : m ≤ m') (hm'N : m' ≤ N) :
    constZModTwoTransition h (truncatedDiagApprox N m') = truncatedDiagApprox N m := by
  have hmN : m ≤ N := h.trans hm'N
  rw [constZModTwoTransition, LinearMap.id_apply]
  rw [truncatedDiagApprox_of_le hm'N, truncatedDiagApprox_of_le hmN]

/-- At every finite stage `N`, `truncatedDiagApprox N` fails global inverse-limit compatibility
across the transition `N ≤ N + 1` (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem not_globally_compatible_truncatedDiagApprox (N : ℕ) :
    ¬ ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'),
      constZModTwoTransition h (truncatedDiagApprox N m') = truncatedDiagApprox N m := by
  intro hglob
  have hstep := hglob (Nat.le_succ N)
  rw [constZModTwoTransition, LinearMap.id_apply] at hstep
  rw [truncatedDiagApprox_of_lt (Nat.lt_succ_self N)] at hstep
  rw [truncatedDiagApprox_of_le (le_refl N)] at hstep
  exact (by decide : (0 : ZMod 2) ≠ 1) hstep

/-- Along any non-principal ultrafilter `U`, `truncatedDiagApprox` stabilizes to `1` at every
level `m : ℕ` (`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem ultrafilterStabilize_truncatedDiagApprox {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) (m : ℕ) :
    ultrafilterStabilize U (fun N ↦ truncatedDiagApprox N m) = 1 := by
  have hAtTop : ∃ N₀ : ℕ, ∀ N ≥ N₀, truncatedDiagApprox N m = (1 : ZMod 2) :=
    ⟨m, fun N hN ↦ truncatedDiagApprox_of_le hN⟩
  rw [ultrafilterStabilize_congr_atTop hU hAtTop]
  exact ultrafilterStabilize_const U 1

/-- Patched inverse-limit section in `InverseLimitMod constZModTwoTransition` produced from
`truncatedDiagApprox` along a non-principal ultrafilter `U`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
noncomputable def truncatedDiagPatchedSection (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U) :
    InverseLimitMod constZModTwoTransition :=
  ultrafilterSection U hU constZModTwoTransition truncatedDiagApprox truncatedDiagApprox_compat_le

/-- Every coordinate of `truncatedDiagPatchedSection U hU` equals `1 : ZMod 2`, even though each
finite approximation `truncatedDiagApprox N` vanishes for `m > N`
(`\label{ex:tw06-padic-and-truncated-witnesses}`). -/
theorem limitProj_truncatedDiagPatchedSection (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U) (m : ℕ) :
    limitProj constZModTwoTransition m (truncatedDiagPatchedSection U hU) = 1 := by
  rw [truncatedDiagPatchedSection, limitProj_ultrafilterSection]
  exact ultrafilterStabilize_truncatedDiagApprox hU m

/-- **Sharpness of `IsNonPrincipalUltrafilter` (`not_compatible_ultrafilterStabilize_pure`)**
(`\label{prop:tw06-sharpness}`): replacing a non-principal ultrafilter by any principal
ultrafilter `pure N₀` fails to produce a compatible element of `InverseLimitMod` from the
level-`N`-compatible approximations `truncatedDiagApprox`. -/
theorem not_compatible_ultrafilterStabilize_pure (N₀ : ℕ) :
    ¬ ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'),
      constZModTwoTransition h
        (ultrafilterStabilize (pure N₀) (fun N ↦ truncatedDiagApprox N m')) =
        ultrafilterStabilize (pure N₀) (fun N ↦ truncatedDiagApprox N m) := by
  intro hcompat
  have hstep := hcompat (Nat.le_succ N₀)
  rw [ultrafilterStabilize_pure, ultrafilterStabilize_pure] at hstep
  rw [constZModTwoTransition, LinearMap.id_apply] at hstep
  rw [truncatedDiagApprox_of_lt (Nat.lt_succ_self N₀)] at hstep
  rw [truncatedDiagApprox_of_le (le_refl N₀)] at hstep
  exact (by decide : (0 : ZMod 2) ≠ 1) hstep

/-- **Sharpness of `[Finite α]` (Fiber Exclusion for `id : ℕ → ℕ`)**
(`\label{prop:tw06-sharpness}`): in an infinite carrier without `[Finite α]`, no fiber of
`id : ℕ → ℕ` belongs to any non-principal ultrafilter `U`. -/
theorem id_fiber_notMem_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) (k : ℕ) :
    {N : ℕ | id N = k} ∉ (U : Filter ℕ) := by
  have hsing : {N : ℕ | id N = k} = ({k} : Set ℕ) := by
    ext N
    simp
  rw [hsing]
  exact singleton_notMem_of_isNonPrincipalUltrafilter hU k

/-- **Sharpness of `[Finite α]` (Failure of Ultrafilter Stabilization on `ℕ`)**
(`\label{prop:tw06-sharpness}`): the unbounded sequence `id : ℕ → ℕ` admits no ultrafilter limit
value in `ℕ` along any non-principal ultrafilter `U`. -/
theorem not_exists_eventually_eq_id_of_isNonPrincipalUltrafilter {U : Ultrafilter ℕ}
    (hU : IsNonPrincipalUltrafilter U) :
    ¬ ∃ k : ℕ, {N : ℕ | id N = k} ∈ (U : Filter ℕ) := by
  rintro ⟨k, hk⟩
  exact id_fiber_notMem_of_isNonPrincipalUltrafilter hU k hk

end NumberTheory.ModularityLifting.UltrafilterLimit

end
