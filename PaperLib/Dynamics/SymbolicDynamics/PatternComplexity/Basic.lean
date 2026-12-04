module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multidimensional Configurations, Planar Periodicity, Pattern Complexity, and Nivat's Conjecture

Foundational definitions and theorems, proved under standard Lean axioms, for configurations
$c : G \to A$ over an additive abelian group $G$, right translation operators $\tau_t$, periodicity
subgroups and periodicity vectors, planar parallelism and directional/rank periodicity on
$\mathbb{Z}^2$, finite-shape pattern complexity $p_c(D) = |P(c, D)| \in \mathbb{N} \cup \{\infty\}$,
Maurice Nivat's 1997 rectangular complexity conjecture, unconditional $1 \times m$ and $n \times 1$
cases of Nivat's conjecture, and explicit planar benchmark configurations.

## Main declarations

- `PaperLib.SymbolicDynamics.configTranslate`, `PaperLib.SymbolicDynamics.configPeriodSubgroup`,
  `PaperLib.SymbolicDynamics.IsPeriodVector`, `PaperLib.SymbolicDynamics.IsPeriodicConfig`: right
  translations $\tau_t(c)_n = c_{n - t}$ on $A^G$, their relation to
  `SymbolicDynamics.FullShift.shift`, periodicity subgroups, periodicity vectors, and periodic
  configurations.
- `PaperLib.SymbolicDynamics.AreParallelZ2`, `PaperLib.SymbolicDynamics.IsPeriodicInDir`,
  `PaperLib.SymbolicDynamics.IsTwoPeriodicConfig`,
  `PaperLib.SymbolicDynamics.IsOnePeriodicConfig`,
  `PaperLib.SymbolicDynamics.isTwoPeriodicConfig_iff_linearIndependent`,
  `PaperLib.SymbolicDynamics.IsTwoPeriodicConfig.exists_axis_periods`,
  `PaperLib.SymbolicDynamics.IsTwoPeriodicConfig.isPeriodicInDir`: planar parallelism on
  $\mathbb{Z}^2$, directional periodicity, linear-independence and axis-period characterizations
  of two-periodic configurations, and one-periodic configurations.
- `PaperLib.SymbolicDynamics.shapePatterns`, `PaperLib.SymbolicDynamics.patternComplexity`,
  `PaperLib.SymbolicDynamics.HasLowComplexityAt`, `PaperLib.SymbolicDynamics.HasLowComplexity`,
  `PaperLib.SymbolicDynamics.HasHighComplexity`,
  `PaperLib.SymbolicDynamics.HasGeneralizedNivatProperty`,
  `PaperLib.SymbolicDynamics.rectShape`, `PaperLib.SymbolicDynamics.NivatConjecture`:
  finite-shape pattern sets, $\mathbb{N}_\infty$-valued pattern complexity, low/high complexity
  predicates, generalized Nivat property, discrete $n \times m$ rectangles, and Nivat's
  conjecture.
- `PaperLib.SymbolicDynamics.HasLowComplexityAt.finite_range`,
  `PaperLib.SymbolicDynamics.nivatConjecture_iff_forall_type`,
  `PaperLib.SymbolicDynamics.isPeriodicInDir_vert_of_hasLowComplexityAt_one_left`,
  `PaperLib.SymbolicDynamics.isPeriodicInDir_horiz_of_hasLowComplexityAt_one_right`: automatic
  finiteness of the symbol range under low complexity, alphabet-universe invariance of Nivat's
  conjecture, and unconditional proofs of the $1 \times m$ and $n \times 1$ cases of Nivat's
  conjecture.
- `PaperLib.SymbolicDynamics.originImpulseConfig`,
  `PaperLib.SymbolicDynamics.horizStripeConfig`: non-periodic planar impulse configuration of
  $n \times m$ complexity $nm + 1$ and one-periodic horizontal stripe configuration.
-/

public section

namespace PaperLib.SymbolicDynamics

open _root_.SymbolicDynamics

/-! ### Right translations, periodicity subgroups, and periodic configurations -/

section TranslationsAndPeriodicity

variable {G A B : Type*} [AddCommGroup G]

/-- Right translation $\tau_t(c)_n = c_{n - t}$ of a configuration $c : G \to A$ by $t \in G$. -/
@[expose]
def configTranslate (t : G) (c : G → A) : G → A :=
  fun n ↦ c (n - t)

lemma configTranslate_def (t : G) (c : G → A) :
    configTranslate t c = fun n ↦ c (n - t) :=
  rfl

@[simp, grind =]
lemma configTranslate_apply (t : G) (c : G → A) (n : G) :
    configTranslate t c n = c (n - t) :=
  rfl

@[simp]
lemma configTranslate_zero (c : G → A) :
    configTranslate (0 : G) c = c := by
  ext n
  simp

lemma configTranslate_add (s t : G) (c : G → A) :
    configTranslate (s + t) c = configTranslate s (configTranslate t c) := by
  ext n
  simp [sub_sub]

lemma configTranslate_comm (s t : G) (c : G → A) :
    configTranslate s (configTranslate t c) = configTranslate t (configTranslate s c) := by
  rw [← configTranslate_add, add_comm, configTranslate_add]

lemma configTranslate_add_comm (s t : G) (c : G → A) :
    configTranslate (s + t) c = configTranslate t (configTranslate s c) := by
  rw [configTranslate_add, configTranslate_comm]

lemma configTranslate_neg (t : G) (c : G → A) :
    configTranslate (-t) c = fun n ↦ c (n + t) := by
  ext n
  simp [sub_neg_eq_add]

@[simp]
lemma configTranslate_neg_cancel_left (t : G) (c : G → A) :
    configTranslate (-t) (configTranslate t c) = c := by
  rw [← configTranslate_add, neg_add_cancel, configTranslate_zero]

@[simp]
lemma configTranslate_neg_cancel_right (t : G) (c : G → A) :
    configTranslate t (configTranslate (-t) c) = c := by
  rw [← configTranslate_add, add_neg_cancel, configTranslate_zero]

@[simp]
lemma configTranslate_neg_eq_self_iff (t : G) (c : G → A) :
    configTranslate (-t) c = c ↔ configTranslate t c = c := by
  constructor <;> intro h
  · simpa using congr_arg (configTranslate t) h.symm
  · simpa using congr_arg (configTranslate (-t)) h.symm

lemma configTranslate_injective (t : G) :
    Function.Injective (configTranslate t : (G → A) → G → A) := by
  intro c₁ c₂ h
  simpa using congr_arg (configTranslate (-t)) h

@[simp]
lemma configTranslate_const (t : G) (a : A) :
    configTranslate t (fun _ : G ↦ a) = fun _ ↦ a :=
  rfl

/-- Right translation by $t$ coincides with `FullShift.shift (-t)` on an additive abelian group. -/
lemma configTranslate_eq_shift_neg (t : G) (c : G → A) :
    configTranslate t c = FullShift.shift (-t) c := by
  ext n
  simp [FullShift.shift_apply, sub_eq_add_neg, add_comm]

lemma comp_configTranslate (f : A → B) (t : G) (c : G → A) :
    f ∘ configTranslate t c = configTranslate t (f ∘ c) :=
  rfl

lemma configTranslate_comp_eq_self_iff {f : A → B} (hf : Function.Injective f) (t : G)
    (c : G → A) :
    configTranslate t (f ∘ c) = f ∘ c ↔ configTranslate t c = c := by
  constructor
  · intro h
    ext n
    exact hf (congr_fun h n)
  · intro h
    rw [← comp_configTranslate, h]

/-- The additive subgroup $\mathrm{Per}(c) = \{t \in G \mid \tau_t(c) = c\}$ of translation periods
of a configuration $c : G \to A$. -/
def configPeriodSubgroup (c : G → A) : AddSubgroup G where
  carrier := {t : G | configTranslate t c = c}
  add_mem' := by
    intro s t hs ht
    simp only [Set.mem_ofPred_eq] at hs ht ⊢
    rw [configTranslate_add, ht, hs]
  zero_mem' := by
    simp
  neg_mem' := by
    intro t ht
    simpa using ht

@[simp, grind =]
lemma mem_configPeriodSubgroup_iff {c : G → A} {t : G} :
    t ∈ configPeriodSubgroup c ↔ configTranslate t c = c :=
  Iff.rfl

lemma configTranslate_zsmul_eq_self {c : G → A} {t : G} (ht : configTranslate t c = c) (k : ℤ) :
    configTranslate (k • t) c = c :=
  (configPeriodSubgroup c).zsmul_mem ht k

lemma configTranslate_nsmul_eq_self {c : G → A} {t : G} (ht : configTranslate t c = c) (n : ℕ) :
    configTranslate (n • t) c = c :=
  (configPeriodSubgroup c).nsmul_mem ht n

/-- A nonzero element $t \in G \setminus \{0\}$ satisfying $\tau_t(c) = c$. -/
@[expose]
def IsPeriodVector (t : G) (c : G → A) : Prop :=
  t ≠ 0 ∧ configTranslate t c = c

lemma isPeriodVector_def (t : G) (c : G → A) :
    IsPeriodVector t c = (t ≠ 0 ∧ configTranslate t c = c) :=
  rfl

@[grind =]
lemma isPeriodVector_iff {t : G} {c : G → A} :
    IsPeriodVector t c ↔ t ≠ 0 ∧ configTranslate t c = c :=
  Iff.rfl

lemma IsPeriodVector.ne_zero {t : G} {c : G → A} (h : IsPeriodVector t c) : t ≠ 0 :=
  h.1

lemma IsPeriodVector.configTranslate_eq {t : G} {c : G → A} (h : IsPeriodVector t c) :
    configTranslate t c = c :=
  h.2

lemma IsPeriodVector.mem_configPeriodSubgroup {t : G} {c : G → A} (h : IsPeriodVector t c) :
    t ∈ configPeriodSubgroup c :=
  h.2

lemma IsPeriodVector.neg {t : G} {c : G → A} (h : IsPeriodVector t c) :
    IsPeriodVector (-t) c :=
  ⟨neg_ne_zero.mpr h.1, (configTranslate_neg_eq_self_iff t c).mpr h.2⟩

lemma isPeriodVector_neg_iff {t : G} {c : G → A} :
    IsPeriodVector (-t) c ↔ IsPeriodVector t c :=
  ⟨fun h ↦ by simpa using h.neg, IsPeriodVector.neg⟩

lemma IsPeriodVector.zsmul [IsAddTorsionFree G] {t : G} {c : G → A} (h : IsPeriodVector t c)
    {k : ℤ} (hk : k ≠ 0) :
    IsPeriodVector (k • t) c :=
  ⟨fun h0 ↦ hk ((IsAddTorsionFree.zsmul_eq_zero_iff_left h.1).mp h0),
    configTranslate_zsmul_eq_self h.2 k⟩

lemma IsPeriodVector.nsmul [IsAddTorsionFree G] {t : G} {c : G → A} (h : IsPeriodVector t c)
    {n : ℕ} (hn : n ≠ 0) :
    IsPeriodVector (n • t) c := by
  simpa [natCast_zsmul] using h.zsmul (Int.natCast_ne_zero.mpr hn)

lemma IsPeriodVector.comp {t : G} {c : G → A} (h : IsPeriodVector t c) (f : A → B) :
    IsPeriodVector t (f ∘ c) :=
  ⟨h.1, by rw [← comp_configTranslate, h.2]⟩

lemma isPeriodVector_comp_iff {t : G} {c : G → A} {f : A → B} (hf : Function.Injective f) :
    IsPeriodVector t (f ∘ c) ↔ IsPeriodVector t c := by
  simp [isPeriodVector_iff, configTranslate_comp_eq_self_iff hf]

/-- A configuration $c : G \to A$ is periodic if it admits a nonzero periodicity vector. -/
@[expose]
def IsPeriodicConfig (c : G → A) : Prop :=
  ∃ t : G, IsPeriodVector t c

lemma isPeriodicConfig_def (c : G → A) :
    IsPeriodicConfig c = ∃ t : G, IsPeriodVector t c :=
  rfl

lemma isPeriodicConfig_iff {c : G → A} :
    IsPeriodicConfig c ↔ ∃ t : G, t ≠ 0 ∧ configTranslate t c = c :=
  Iff.rfl

lemma isPeriodicConfig_const [Nontrivial G] (a : A) :
    IsPeriodicConfig (fun _ : G ↦ a) := by
  obtain ⟨t, ht⟩ := exists_ne (0 : G)
  exact ⟨t, ht, rfl⟩

lemma IsPeriodicConfig.comp {c : G → A} (h : IsPeriodicConfig c) (f : A → B) :
    IsPeriodicConfig (f ∘ c) := by
  rcases h with ⟨t, ht⟩
  exact ⟨t, ht.comp f⟩

lemma isPeriodicConfig_comp_iff {c : G → A} {f : A → B} (hf : Function.Injective f) :
    IsPeriodicConfig (f ∘ c) ↔ IsPeriodicConfig c := by
  simp_rw [isPeriodicConfig_def, isPeriodVector_comp_iff hf]

@[simp]
lemma isPeriodicConfig_configTranslate_iff (s : G) (c : G → A) :
    IsPeriodicConfig (configTranslate s c) ↔ IsPeriodicConfig c := by
  refine ⟨fun ⟨t, ht, htc⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, htc⟩ ↦ ⟨t, ht, ?_⟩⟩
  · apply configTranslate_injective s
    rwa [configTranslate_comm]
  · rw [configTranslate_comm, htc]

end TranslationsAndPeriodicity

/-! ### Planar directions and directional/rank periodicity on $\mathbb{Z}^2$ -/

section PlanarPeriodicity

/-- Two vectors $u, v \in \mathbb{Z}^2$ are parallel if $u_1 v_2 = u_2 v_1$. -/
@[expose]
def AreParallelZ2 (u v : ℤ × ℤ) : Prop :=
  u.1 * v.2 = u.2 * v.1

lemma areParallelZ2_def (u v : ℤ × ℤ) :
    AreParallelZ2 u v = (u.1 * v.2 = u.2 * v.1) :=
  rfl

@[simp, grind =]
lemma areParallelZ2_iff {u v : ℤ × ℤ} :
    AreParallelZ2 u v ↔ u.1 * v.2 = u.2 * v.1 :=
  Iff.rfl

@[refl]
lemma AreParallelZ2.refl (u : ℤ × ℤ) : AreParallelZ2 u u :=
  mul_comm u.1 u.2

@[symm]
lemma AreParallelZ2.symm {u v : ℤ × ℤ} (h : AreParallelZ2 u v) : AreParallelZ2 v u := by
  simp only [areParallelZ2_iff] at h ⊢
  linear_combination -h

lemma areParallelZ2_comm {u v : ℤ × ℤ} :
    AreParallelZ2 u v ↔ AreParallelZ2 v u :=
  ⟨AreParallelZ2.symm, AreParallelZ2.symm⟩

/-- Parallelism on $\mathbb{Z}^2$ is transitive through any nonzero intermediate vector
$v \neq 0$. -/
lemma AreParallelZ2.trans_of_ne_zero {u v w : ℤ × ℤ} (hv : v ≠ 0)
    (huv : AreParallelZ2 u v) (hvw : AreParallelZ2 v w) :
    AreParallelZ2 u w := by
  simp only [areParallelZ2_iff] at huv hvw ⊢
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun hv2 ↦ hv (Prod.ext hv1 hv2)
    apply mul_right_cancel₀ hv2
    linear_combination w.2 * huv + u.2 * hvw
  · apply mul_right_cancel₀ hv1
    linear_combination w.1 * huv + u.1 * hvw

lemma areParallelZ2_zero_left (v : ℤ × ℤ) : AreParallelZ2 0 v := by
  simp

lemma areParallelZ2_zero_right (u : ℤ × ℤ) : AreParallelZ2 u 0 := by
  simp

lemma AreParallelZ2.neg_left {u v : ℤ × ℤ} (h : AreParallelZ2 u v) :
    AreParallelZ2 (-u) v := by
  simp only [areParallelZ2_iff, Prod.fst_neg, Prod.snd_neg] at h ⊢
  linear_combination -h

lemma AreParallelZ2.neg_right {u v : ℤ × ℤ} (h : AreParallelZ2 u v) :
    AreParallelZ2 u (-v) := by
  simp only [areParallelZ2_iff, Prod.fst_neg, Prod.snd_neg] at h ⊢
  linear_combination -h

lemma areParallelZ2_neg_left {u v : ℤ × ℤ} :
    AreParallelZ2 (-u) v ↔ AreParallelZ2 u v :=
  ⟨fun h ↦ by simpa using h.neg_left, AreParallelZ2.neg_left⟩

lemma areParallelZ2_neg_right {u v : ℤ × ℤ} :
    AreParallelZ2 u (-v) ↔ AreParallelZ2 u v :=
  ⟨fun h ↦ by simpa using h.neg_right, AreParallelZ2.neg_right⟩

lemma areParallelZ2_zsmul_left (k : ℤ) {u v : ℤ × ℤ} (h : AreParallelZ2 u v) :
    AreParallelZ2 (k • u) v := by
  simp only [areParallelZ2_iff, Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id] at h ⊢
  linear_combination k * h

lemma areParallelZ2_zsmul_right (k : ℤ) {u v : ℤ × ℤ} (h : AreParallelZ2 u v) :
    AreParallelZ2 u (k • v) := by
  simp only [areParallelZ2_iff, Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id] at h ⊢
  linear_combination k * h

lemma areParallelZ2_zsmul_self_left (k : ℤ) (u : ℤ × ℤ) :
    AreParallelZ2 (k • u) u :=
  areParallelZ2_zsmul_left k (.refl u)

lemma areParallelZ2_zsmul_self_right (k : ℤ) (u : ℤ × ℤ) :
    AreParallelZ2 u (k • u) :=
  areParallelZ2_zsmul_right k (.refl u)

/-- For $u \neq 0$, a vector $v \in \mathbb{Z}^2$ is parallel to $u$ if and only if $v = r u$ in
$\mathbb{Q}^2$ for some $r \in \mathbb{Q}$. -/
lemma areParallelZ2_iff_exists_rat {u v : ℤ × ℤ} (hu : u ≠ 0) :
    AreParallelZ2 u v ↔ ∃ r : ℚ, (v.1 : ℚ) = r * u.1 ∧ (v.2 : ℚ) = r * u.2 := by
  rw [areParallelZ2_iff]
  constructor
  · intro h
    have hq : (u.1 : ℚ) * v.2 = u.2 * v.1 := by exact_mod_cast h
    by_cases hu1 : u.1 = 0
    · have hu2 : u.2 ≠ 0 := fun hu2 ↦ hu (Prod.ext hu1 hu2)
      have hu2q : (u.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu2
      refine ⟨(v.2 : ℚ) / u.2, ?_, (div_mul_cancel₀ _ hu2q).symm⟩
      have hv1 : (v.1 : ℚ) = 0 := by
        apply mul_left_cancel₀ hu2q
        simpa [hu1] using hq.symm
      simp [hu1, hv1]
    · have hu1q : (u.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu1
      refine ⟨(v.1 : ℚ) / u.1, (div_mul_cancel₀ _ hu1q).symm, ?_⟩
      apply mul_left_cancel₀ hu1q
      calc
        (u.1 : ℚ) * v.2 = v.1 * u.2 := by rw [hq, mul_comm]
        _ = ((u.1 : ℚ) * ((v.1 : ℚ) / u.1)) * u.2 := by rw [mul_div_cancel₀ _ hu1q]
        _ = u.1 * ((v.1 : ℚ) / u.1 * u.2) := by ring
  · rintro ⟨r, hr1, hr2⟩
    have hq : (u.1 : ℚ) * v.2 = u.2 * v.1 := by
      rw [hr1, hr2]
      ring
    exact_mod_cast hq

/-- Two vectors in $\mathbb{Z}^2$ are non-parallel if and only if they are $\mathbb{Z}$-linearly
independent. -/
lemma not_areParallelZ2_iff_linearIndependent {t₁ t₂ : ℤ × ℤ} :
    ¬ AreParallelZ2 t₁ t₂ ↔ LinearIndependent ℤ ![t₁, t₂] := by
  rw [Fintype.linearIndependent_iff]
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, areParallelZ2_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, zsmul_eq_mul, Int.cast_id]
  constructor
  · intro hne g hg
    rcases hg with ⟨hg1, hg2⟩
    have hdet : t₁.1 * t₂.2 - t₁.2 * t₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hg0 : g 0 * (t₁.1 * t₂.2 - t₁.2 * t₂.1) = 0 := by
      linear_combination t₂.2 * hg1 - t₂.1 * hg2
    have hg1' : g 1 * (t₁.1 * t₂.2 - t₁.2 * t₂.1) = 0 := by
      linear_combination t₁.1 * hg2 - t₁.2 * hg1
    exact ⟨(mul_eq_zero.mp hg0).resolve_right hdet, (mul_eq_zero.mp hg1').resolve_right hdet⟩
  · intro hli hpar
    by_cases ht1 : t₁ = 0
    · subst ht1
      exact one_ne_zero (hli ![1, 0] (by simp)).1
    · by_cases ht11 : t₁.1 = 0
      · have ht12 : t₁.2 ≠ 0 := fun ht12 ↦ ht1 (Prod.ext ht11 ht12)
        have hrel := hli ![t₂.2, -t₁.2] (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linear_combination hpar, by ring⟩)
        exact ht12 (neg_eq_zero.mp (by simpa using hrel.2))
      · have hrel := hli ![t₂.1, -t₁.1] (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by ring, by linear_combination -hpar⟩)
        exact ht11 (neg_eq_zero.mp (by simpa using hrel.2))

/-- A configuration $c : \mathbb{Z}^2 \to A$ is periodic in direction $u \in \mathbb{Z}^2$ if
$u \neq 0$ and $c$ admits a nonzero period vector parallel to $u$. -/
@[expose]
def IsPeriodicInDir {A : Type*} (u : ℤ × ℤ) (c : ℤ × ℤ → A) : Prop :=
  u ≠ 0 ∧ ∃ t : ℤ × ℤ, t ≠ 0 ∧ AreParallelZ2 t u ∧ configTranslate t c = c

lemma isPeriodicInDir_def {A : Type*} (u : ℤ × ℤ) (c : ℤ × ℤ → A) :
    IsPeriodicInDir u c =
      (u ≠ 0 ∧ ∃ t : ℤ × ℤ, t ≠ 0 ∧ AreParallelZ2 t u ∧ configTranslate t c = c) :=
  rfl

/-- A configuration $c : \mathbb{Z}^2 \to A$ is periodic in direction $u$ if and only if $u \neq 0$
and $\tau_{k u}(c) = c$ for some nonzero integer $k \in \mathbb{Z} \setminus \{0\}$. -/
lemma isPeriodicInDir_iff_exists_zsmul {A : Type*} {u : ℤ × ℤ} {c : ℤ × ℤ → A} :
    IsPeriodicInDir u c ↔ u ≠ 0 ∧ ∃ k : ℤ, k ≠ 0 ∧ configTranslate (k • u) c = c := by
  constructor
  · rintro ⟨hu, t, ht, htu, htc⟩
    refine ⟨hu, ?_⟩
    rw [areParallelZ2_iff] at htu
    by_cases ht1 : t.1 = 0
    · have ht2 : t.2 ≠ 0 := fun ht2 ↦ ht (Prod.ext ht1 ht2)
      have hrel : t.2 • u = u.2 • t := by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]
        · linear_combination -htu
        · ring
      exact ⟨t.2, ht2, hrel ▸ configTranslate_zsmul_eq_self htc u.2⟩
    · have hrel : t.1 • u = u.1 • t := by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]
        · ring
        · linear_combination htu
      exact ⟨t.1, ht1, hrel ▸ configTranslate_zsmul_eq_self htc u.1⟩
  · rintro ⟨hu, k, hk, hkc⟩
    have hku : k • u ≠ 0 :=
      fun h0 ↦ hk ((IsAddTorsionFree.zsmul_eq_zero_iff_left hu).mp h0)
    exact ⟨hu, k • u, hku, areParallelZ2_zsmul_self_left k u, hkc⟩

/-- A configuration $c : \mathbb{Z}^2 \to A$ is periodic in direction $u$ if and only if $u \neq 0$
and $\tau_{n u}(c) = c$ for some positive integer $n \ge 1$. -/
lemma isPeriodicInDir_iff_exists_nsmul {A : Type*} {u : ℤ × ℤ} {c : ℤ × ℤ → A} :
    IsPeriodicInDir u c ↔ u ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ configTranslate ((n : ℤ) • u) c = c := by
  rw [isPeriodicInDir_iff_exists_zsmul]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk, hkc⟩
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk, ?_⟩
    rcases Int.natAbs_eq k with hpos | hneg
    · rwa [← hpos]
    · have hneg' : (k.natAbs : ℤ) • u = -(k • u) := by
        calc
          (k.natAbs : ℤ) • u = (-k) • u := by congr 1; omega
          _ = -(k • u) := neg_smul k u
      rw [hneg', configTranslate_neg_eq_self_iff]
      exact hkc
  · rintro ⟨n, hn, hnc⟩
    exact ⟨(n : ℤ), Int.natCast_ne_zero.mpr hn.ne', hnc⟩

lemma IsPeriodicInDir.isPeriodicConfig {A : Type*} {u : ℤ × ℤ} {c : ℤ × ℤ → A}
    (h : IsPeriodicInDir u c) :
    IsPeriodicConfig c := by
  rcases h with ⟨_, t, ht, _, htc⟩
  exact ⟨t, ht, htc⟩

lemma IsPeriodicInDir.of_areParallelZ2 {A : Type*} {u v : ℤ × ℤ} {c : ℤ × ℤ → A}
    (hv : v ≠ 0) (huv : AreParallelZ2 u v) (h : IsPeriodicInDir u c) :
    IsPeriodicInDir v c := by
  rcases h with ⟨hu, t, ht, htu, htc⟩
  exact ⟨hv, t, ht, htu.trans_of_ne_zero hu huv, htc⟩

lemma IsPeriodicInDir.neg {A : Type*} {u : ℤ × ℤ} {c : ℤ × ℤ → A} (h : IsPeriodicInDir u c) :
    IsPeriodicInDir (-u) c :=
  h.of_areParallelZ2 (neg_ne_zero.mpr h.1) (.neg_right (.refl u))

@[simp]
lemma isPeriodicInDir_neg_iff {A : Type*} {u : ℤ × ℤ} {c : ℤ × ℤ → A} :
    IsPeriodicInDir (-u) c ↔ IsPeriodicInDir u c :=
  ⟨fun h ↦ by simpa using h.neg, IsPeriodicInDir.neg⟩

lemma IsPeriodicInDir.comp {A B : Type*} {u : ℤ × ℤ} {c : ℤ × ℤ → A}
    (h : IsPeriodicInDir u c) (f : A → B) :
    IsPeriodicInDir u (f ∘ c) := by
  rcases h with ⟨hu, t, ht, htu, htc⟩
  exact ⟨hu, t, ht, htu, by rw [← comp_configTranslate, htc]⟩

/-- A planar configuration $c : \mathbb{Z}^2 \to A$ is two-periodic (doubly periodic) if it admits
two non-parallel translation periods. -/
@[expose]
def IsTwoPeriodicConfig {A : Type*} (c : ℤ × ℤ → A) : Prop :=
  ∃ t₁ t₂ : ℤ × ℤ, ¬ AreParallelZ2 t₁ t₂ ∧ configTranslate t₁ c = c ∧ configTranslate t₂ c = c

lemma isTwoPeriodicConfig_def {A : Type*} (c : ℤ × ℤ → A) :
    IsTwoPeriodicConfig c =
      ∃ t₁ t₂ : ℤ × ℤ,
        ¬ AreParallelZ2 t₁ t₂ ∧ configTranslate t₁ c = c ∧ configTranslate t₂ c = c :=
  rfl

/-- A planar configuration is two-periodic if and only if it admits two $\mathbb{Z}$-linearly
independent periodicity vectors. -/
lemma isTwoPeriodicConfig_iff_linearIndependent {A : Type*} {c : ℤ × ℤ → A} :
    IsTwoPeriodicConfig c ↔
      ∃ t₁ t₂ : ℤ × ℤ,
        LinearIndependent ℤ ![t₁, t₂] ∧ IsPeriodVector t₁ c ∧ IsPeriodVector t₂ c := by
  constructor
  · rintro ⟨t₁, t₂, hnp, hc₁, hc₂⟩
    have hli : LinearIndependent ℤ ![t₁, t₂] := not_areParallelZ2_iff_linearIndependent.mp hnp
    have ht₁ : t₁ ≠ 0 := fun h0 ↦ hnp (h0 ▸ areParallelZ2_zero_left t₂)
    have ht₂ : t₂ ≠ 0 := fun h0 ↦ hnp (h0 ▸ areParallelZ2_zero_right t₁)
    exact ⟨t₁, t₂, hli, ⟨ht₁, hc₁⟩, ⟨ht₂, hc₂⟩⟩
  · rintro ⟨t₁, t₂, hli, ht₁, ht₂⟩
    exact ⟨t₁, t₂, not_areParallelZ2_iff_linearIndependent.mpr hli, ht₁.2, ht₂.2⟩

/-- Every two-periodic planar configuration admits a common positive integer period $k \ge 1$ along
both coordinate axes $(k, 0)$ and $(0, k)$. -/
lemma IsTwoPeriodicConfig.exists_axis_periods {A : Type*} {c : ℤ × ℤ → A}
    (h : IsTwoPeriodicConfig c) :
    ∃ k : ℕ, 0 < k ∧ configTranslate ((k : ℤ), (0 : ℤ)) c = c ∧
      configTranslate ((0 : ℤ), (k : ℤ)) c = c := by
  rcases h with ⟨t₁, t₂, hnp, hc₁, hc₂⟩
  rw [areParallelZ2_iff] at hnp
  let Δ : ℤ := t₁.1 * t₂.2 - t₁.2 * t₂.1
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hnp
  have hx_mem : (Δ, (0 : ℤ)) ∈ configPeriodSubgroup c := by
    have hcomb : t₂.2 • t₁ - t₁.2 • t₂ = (Δ, (0 : ℤ)) := by
      ext <;> simp [Δ] <;> ring
    rw [← hcomb]
    exact (configPeriodSubgroup c).sub_mem
      ((configPeriodSubgroup c).zsmul_mem hc₁ t₂.2)
      ((configPeriodSubgroup c).zsmul_mem hc₂ t₁.2)
  have hy_mem : ((0 : ℤ), Δ) ∈ configPeriodSubgroup c := by
    have hcomb : t₁.1 • t₂ - t₂.1 • t₁ = ((0 : ℤ), Δ) := by
      ext <;> simp [Δ] <;> ring
    rw [← hcomb]
    exact (configPeriodSubgroup c).sub_mem
      ((configPeriodSubgroup c).zsmul_mem hc₂ t₁.1)
      ((configPeriodSubgroup c).zsmul_mem hc₁ t₂.1)
  refine ⟨Δ.natAbs, Int.natAbs_pos.mpr hΔ, ?_, ?_⟩
  · rcases Int.natAbs_eq Δ with hpos | hneg
    · simpa [← hpos] using hx_mem
    · have hneg' : ((Δ.natAbs : ℤ), (0 : ℤ)) = -(Δ, (0 : ℤ)) := by
        (ext <;> simp); omega
      rw [hneg']
      exact (configPeriodSubgroup c).neg_mem hx_mem
  · rcases Int.natAbs_eq Δ with hpos | hneg
    · simpa [← hpos] using hy_mem
    · have hneg' : ((0 : ℤ), (Δ.natAbs : ℤ)) = -((0 : ℤ), Δ) := by
        (ext <;> simp); omega
      rw [hneg']
      exact (configPeriodSubgroup c).neg_mem hy_mem

/-- Every two-periodic planar configuration is periodic in every nonzero direction
$u \in \mathbb{Z}^2 \setminus \{0\}$. -/
lemma IsTwoPeriodicConfig.isPeriodicInDir {A : Type*} {c : ℤ × ℤ → A}
    (h : IsTwoPeriodicConfig c) {u : ℤ × ℤ} (hu : u ≠ 0) :
    IsPeriodicInDir u c := by
  obtain ⟨k, hk, hkx, hky⟩ := h.exists_axis_periods
  rw [isPeriodicInDir_iff_exists_nsmul]
  refine ⟨hu, k, hk, ?_⟩
  have hcomb : (k : ℤ) • u = u.1 • ((k : ℤ), (0 : ℤ)) + u.2 • ((0 : ℤ), (k : ℤ)) := by
    ext <;> simp [mul_comm]
  rw [← mem_configPeriodSubgroup_iff, hcomb]
  exact (configPeriodSubgroup c).add_mem
    ((configPeriodSubgroup c).zsmul_mem hkx u.1)
    ((configPeriodSubgroup c).zsmul_mem hky u.2)

lemma IsTwoPeriodicConfig.isPeriodicConfig {A : Type*} {c : ℤ × ℤ → A}
    (h : IsTwoPeriodicConfig c) :
    IsPeriodicConfig c :=
  (h.isPeriodicInDir (by decide : ((1 : ℤ), (0 : ℤ)) ≠ 0)).isPeriodicConfig

/-- A planar configuration $c : \mathbb{Z}^2 \to A$ is one-periodic (singly periodic) if it is
periodic and not two-periodic. -/
@[expose]
def IsOnePeriodicConfig {A : Type*} (c : ℤ × ℤ → A) : Prop :=
  IsPeriodicConfig c ∧ ¬ IsTwoPeriodicConfig c

lemma isOnePeriodicConfig_def {A : Type*} (c : ℤ × ℤ → A) :
    IsOnePeriodicConfig c = (IsPeriodicConfig c ∧ ¬ IsTwoPeriodicConfig c) :=
  rfl

@[grind =]
lemma isOnePeriodicConfig_iff {A : Type*} {c : ℤ × ℤ → A} :
    IsOnePeriodicConfig c ↔ IsPeriodicConfig c ∧ ¬ IsTwoPeriodicConfig c :=
  Iff.rfl

end PlanarPeriodicity

/-! ### Finite-shape patterns, pattern complexity, and Nivat's conjecture -/

section PatternComplexity

variable {G A B : Type*} [AddCommGroup G]

/-- The set $P(c, D) \subseteq A^D$ of finite-shape $D$-patterns occurring in $c : G \to A$ across
all translations $t \in G$. -/
@[expose]
def shapePatterns (c : G → A) (D : Finset G) : Set (D → A) :=
  Set.range fun t : G ↦ fun d : D ↦ configTranslate t c d.1

lemma shapePatterns_def (c : G → A) (D : Finset G) :
    shapePatterns c D = Set.range fun t : G ↦ fun d : D ↦ configTranslate t c d.1 :=
  rfl

@[grind =]
lemma mem_shapePatterns_iff {c : G → A} {D : Finset G} {w : D → A} :
    w ∈ shapePatterns c D ↔ ∃ t : G, (fun d : D ↦ configTranslate t c d.1) = w :=
  Iff.rfl

lemma shapePatterns_nonempty (c : G → A) (D : Finset G) :
    (shapePatterns c D).Nonempty :=
  ⟨fun d ↦ configTranslate 0 c d.1, 0, rfl⟩

@[simp]
lemma shapePatterns_empty (c : G → A) :
    shapePatterns c (∅ : Finset G) = Set.univ := by
  ext w
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

lemma finite_shapePatterns_of_finite_range {c : G → A} (hc : (Set.range c).Finite)
    (D : Finset G) :
    (shapePatterns c D).Finite := by
  let E := Set.range c
  have : Finite E := hc.to_subtype
  let lift : (D → E) → (D → A) := fun u d ↦ (u d).1
  refine (Set.finite_univ.image lift).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨fun d ↦ ⟨c (d.1 - t), d.1 - t, rfl⟩, trivial, rfl⟩

@[simp]
lemma shapePatterns_configTranslate (s : G) (c : G → A) (D : Finset G) :
    shapePatterns (configTranslate s c) D = shapePatterns c D := by
  ext w
  simp only [mem_shapePatterns_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t + s, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t - s, ?_⟩⟩
  · rwa [← configTranslate_add] at ht
  · rwa [← configTranslate_add, sub_add_cancel]

/-- The pattern complexity $p_c(D) = |P(c, D)| \in \mathbb{N}_\infty$ of a configuration
$c : G \to A$ on a finite shape $D \subseteq G$. -/
@[expose]
noncomputable def patternComplexity (c : G → A) (D : Finset G) : ℕ∞ :=
  ENat.card (shapePatterns c D)

lemma patternComplexity_def (c : G → A) (D : Finset G) :
    patternComplexity c D = ENat.card (shapePatterns c D) :=
  rfl

lemma patternComplexity_eq_encard (c : G → A) (D : Finset G) :
    patternComplexity c D = (shapePatterns c D).encard :=
  rfl

lemma one_le_patternComplexity (c : G → A) (D : Finset G) :
    1 ≤ patternComplexity c D :=
  Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr (shapePatterns_nonempty c D))

@[simp]
lemma patternComplexity_empty (c : G → A) :
    patternComplexity c (∅ : Finset G) = 1 := by
  rw [patternComplexity_eq_encard, shapePatterns_empty, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_unique, Nat.cast_one]

lemma patternComplexity_eq_ncard_of_finite {c : G → A} {D : Finset G}
    (h : (shapePatterns c D).Finite) :
    patternComplexity c D = ((shapePatterns c D).ncard : ℕ∞) :=
  h.cast_ncard_eq.symm

lemma patternComplexity_mono (c : G → A) {D₁ D₂ : Finset G} (h : D₁ ⊆ D₂) :
    patternComplexity c D₁ ≤ patternComplexity c D₂ := by
  let restrict : (D₂ → A) → (D₁ → A) := fun w d ↦ w ⟨d.1, h d.2⟩
  have himg : shapePatterns c D₁ = restrict '' shapePatterns c D₂ := by
    ext w
    simp only [mem_shapePatterns_iff, Set.mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨fun d ↦ configTranslate t c d.1, ⟨t, rfl⟩, ht⟩, ?_⟩
    rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  rw [patternComplexity_eq_encard, patternComplexity_eq_encard, himg]
  exact Set.encard_image_le restrict (shapePatterns c D₂)

lemma patternComplexity_comp_le (f : A → B) (c : G → A) (D : Finset G) :
    patternComplexity (f ∘ c) D ≤ patternComplexity c D := by
  let post : (D → A) → (D → B) := fun w ↦ f ∘ w
  have himg : shapePatterns (f ∘ c) D = post '' shapePatterns c D := by
    ext w
    simp only [mem_shapePatterns_iff, Set.mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨fun d ↦ configTranslate t c d.1, ⟨t, rfl⟩, ht⟩, ?_⟩
    rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  rw [patternComplexity_eq_encard, patternComplexity_eq_encard, himg]
  exact Set.encard_image_le post (shapePatterns c D)

lemma patternComplexity_comp_of_injective {f : A → B} (hf : Function.Injective f) (c : G → A)
    (D : Finset G) :
    patternComplexity (f ∘ c) D = patternComplexity c D := by
  let post : (D → A) → (D → B) := fun w ↦ f ∘ w
  have hpost : Function.Injective post := fun w₁ w₂ h ↦ funext fun d ↦ hf (congr_fun h d)
  have himg : shapePatterns (f ∘ c) D = post '' shapePatterns c D := by
    ext w
    simp only [mem_shapePatterns_iff, Set.mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨fun d ↦ configTranslate t c d.1, ⟨t, rfl⟩, ht⟩, ?_⟩
    rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  rw [patternComplexity_eq_encard, patternComplexity_eq_encard, himg, hpost.encard_image]

@[simp]
lemma patternComplexity_map_addLeft (s : G) (c : G → A) (D : Finset G) :
    patternComplexity c (D.map (Equiv.addLeft s).toEmbedding) = patternComplexity c D := by
  let D' := D.map (Equiv.addLeft s).toEmbedding
  let pull : (D' → A) → (D → A) :=
    fun w d ↦ w ⟨s + d.1, Finset.mem_map.mpr ⟨d.1, d.2, rfl⟩⟩
  have hpull : Function.Injective pull := by
    intro w₁ w₂ h
    ext ⟨y, hy⟩
    rcases Finset.mem_map.mp hy with ⟨x, hx, hxs⟩
    change s + x = y at hxs
    subst hxs
    exact congr_fun h ⟨x, hx⟩
  have himg : pull '' shapePatterns c D' = shapePatterns c D := by
    ext w
    simp only [Set.mem_image, mem_shapePatterns_iff]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t - s, funext fun d ↦ ?_⟩
      change c (d.1 - (t - s)) = c ((s + d.1) - t)
      congr 1
      abel
    · rintro ⟨t, rfl⟩
      refine ⟨fun d' ↦ configTranslate (t + s) c d'.1, ⟨t + s, rfl⟩, funext fun d ↦ ?_⟩
      change c ((s + d.1) - (t + s)) = c (d.1 - t)
      congr 1
      abel
  rw [patternComplexity_eq_encard, patternComplexity_eq_encard, ← himg, hpull.encard_image]

@[simp]
lemma patternComplexity_configTranslate (s : G) (c : G → A) (D : Finset G) :
    patternComplexity (configTranslate s c) D = patternComplexity c D := by
  simp [patternComplexity_def]

/-- A configuration $c : G \to A$ has low complexity at a finite shape $D \subseteq G$ if
$p_c(D) \le |D|$. -/
@[expose]
def HasLowComplexityAt (c : G → A) (D : Finset G) : Prop :=
  patternComplexity c D ≤ (D.card : ℕ∞)

lemma hasLowComplexityAt_def (c : G → A) (D : Finset G) :
    HasLowComplexityAt c D = (patternComplexity c D ≤ (D.card : ℕ∞)) :=
  rfl

@[simp, grind =]
lemma hasLowComplexityAt_iff {c : G → A} {D : Finset G} :
    HasLowComplexityAt c D ↔ patternComplexity c D ≤ (D.card : ℕ∞) :=
  Iff.rfl

lemma hasLowComplexityAt_iff_finite_and_ncard_le {c : G → A} {D : Finset G} :
    HasLowComplexityAt c D ↔
      (shapePatterns c D).Finite ∧ (shapePatterns c D).ncard ≤ D.card := by
  rw [hasLowComplexityAt_iff, patternComplexity_eq_encard]
  constructor
  · intro h
    have hfin : (shapePatterns c D).Finite := Set.finite_of_encard_le_coe h
    exact ⟨hfin, Nat.cast_le.mp (hfin.cast_ncard_eq.trans_le h)⟩
  · rintro ⟨hfin, hle⟩
    exact hfin.cast_ncard_eq.symm.trans_le (Nat.cast_le.mpr hle)

/-- No configuration has low complexity on the empty shape (`1 ≤ 0` is false). -/
lemma not_hasLowComplexityAt_empty (c : G → A) :
    ¬ HasLowComplexityAt c (∅ : Finset G) := by
  simp [HasLowComplexityAt]

lemma HasLowComplexityAt.nonempty_shape {c : G → A} {D : Finset G}
    (h : HasLowComplexityAt c D) :
    D.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact not_hasLowComplexityAt_empty c h

/-- Any configuration with low complexity at $D$ takes finitely many symbol values, with
$|\mathrm{range}(c)| \le |D|$. -/
lemma HasLowComplexityAt.finite_range {c : G → A} {D : Finset G}
    (h : HasLowComplexityAt c D) :
    (Set.range c).Finite ∧ (Set.range c).ncard ≤ D.card := by
  obtain ⟨d₀, hd₀⟩ := h.nonempty_shape
  let ev : (D → A) → A := fun w ↦ w ⟨d₀, hd₀⟩
  have hrange : Set.range c = ev '' shapePatterns c D := by
    ext a
    simp only [Set.mem_range, Set.mem_image, mem_shapePatterns_iff]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨fun d ↦ configTranslate (d₀ - n) c d.1, ⟨d₀ - n, rfl⟩, ?_⟩
      simp [ev]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨d₀ - t, rfl⟩
  have hle : (Set.range c).encard ≤ (D.card : ℕ∞) := by
    rw [hrange]
    exact (Set.encard_image_le ev (shapePatterns c D)).trans h
  have hfin : (Set.range c).Finite := Set.finite_of_encard_le_coe hle
  exact ⟨hfin, Nat.cast_le.mp (hfin.cast_ncard_eq.trans_le hle)⟩

lemma HasLowComplexityAt.comp {c : G → A} {D : Finset G} (h : HasLowComplexityAt c D)
    (f : A → B) :
    HasLowComplexityAt (f ∘ c) D :=
  (patternComplexity_comp_le f c D).trans h

lemma hasLowComplexityAt_comp_iff_of_injective {f : A → B} (hf : Function.Injective f)
    {c : G → A} {D : Finset G} :
    HasLowComplexityAt (f ∘ c) D ↔ HasLowComplexityAt c D := by
  simp [HasLowComplexityAt, patternComplexity_comp_of_injective hf]

lemma hasLowComplexityAt_configTranslate_iff (s : G) (c : G → A) (D : Finset G) :
    HasLowComplexityAt (configTranslate s c) D ↔ HasLowComplexityAt c D := by
  simp [HasLowComplexityAt]

/-- A configuration $c : G \to A$ has low pattern complexity if $p_c(D) \le |D|$ for some finite
shape $D \subseteq G$. -/
@[expose]
def HasLowComplexity (c : G → A) : Prop :=
  ∃ D : Finset G, HasLowComplexityAt c D

lemma hasLowComplexity_def (c : G → A) :
    HasLowComplexity c = ∃ D : Finset G, HasLowComplexityAt c D :=
  rfl

lemma hasLowComplexity_iff {c : G → A} :
    HasLowComplexity c ↔ ∃ D : Finset G, patternComplexity c D ≤ (D.card : ℕ∞) :=
  Iff.rfl

lemma HasLowComplexity.finite_range {c : G → A} (h : HasLowComplexity c) :
    (Set.range c).Finite := by
  rcases h with ⟨D, hD⟩
  exact hD.finite_range.1

lemma HasLowComplexity.comp {c : G → A} (h : HasLowComplexity c) (f : A → B) :
    HasLowComplexity (f ∘ c) := by
  rcases h with ⟨D, hD⟩
  exact ⟨D, hD.comp f⟩

lemma hasLowComplexity_comp_iff_of_injective {f : A → B} (hf : Function.Injective f)
    {c : G → A} :
    HasLowComplexity (f ∘ c) ↔ HasLowComplexity c := by
  simp_rw [hasLowComplexity_def, hasLowComplexityAt_comp_iff_of_injective hf]

/-- A configuration $c : G \to A$ has high pattern complexity if $p_c(D) > |D|$ for every finite
shape $D \subseteq G$. -/
@[expose]
def HasHighComplexity (c : G → A) : Prop :=
  ¬ HasLowComplexity c

lemma hasHighComplexity_def (c : G → A) :
    HasHighComplexity c = ¬ HasLowComplexity c :=
  rfl

lemma hasHighComplexity_iff {c : G → A} :
    HasHighComplexity c ↔ ∀ D : Finset G, (D.card : ℕ∞) < patternComplexity c D := by
  simp [HasHighComplexity, HasLowComplexity, HasLowComplexityAt]

/-- A set of configurations $S \subseteq A^G$ satisfies the generalized Nivat property if every
low-complexity configuration in $S$ is periodic. -/
@[expose]
def HasGeneralizedNivatProperty (S : Set (G → A)) : Prop :=
  ∀ c ∈ S, HasLowComplexity c → IsPeriodicConfig c

lemma hasGeneralizedNivatProperty_def (S : Set (G → A)) :
    HasGeneralizedNivatProperty S = ∀ c ∈ S, HasLowComplexity c → IsPeriodicConfig c :=
  rfl

lemma hasGeneralizedNivatProperty_iff {S : Set (G → A)} :
    HasGeneralizedNivatProperty S ↔ ∀ c ∈ S, HasLowComplexity c → IsPeriodicConfig c :=
  Iff.rfl

end PatternComplexity

/-! ### Discrete rectangles, Nivat's conjecture, thin-rectangle cases, and benchmarks -/

section NivatConjectureAndBenchmarks

/-- The discrete $n \times m$ rectangle $\{1, \dots, n\} \times \{1, \dots, m\} \subseteq
\mathbb{Z}^2$. -/
@[expose]
def rectShape (n m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) m

lemma rectShape_def (n m : ℕ) :
    rectShape n m = Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) m :=
  rfl

@[grind =]
lemma mem_rectShape_iff {n m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectShape n m ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ m) := by
  simp [rectShape]

@[simp]
lemma card_rectShape (n m : ℕ) :
    (rectShape n m).card = n * m := by
  have hcard (k : ℕ) : (Finset.Icc (1 : ℤ) k).card = k := by
    rw [Int.card_Icc]
    omega
  rw [rectShape, Finset.card_product, hcard, hcard]

@[simp]
lemma rectShape_zero_left (m : ℕ) :
    rectShape 0 m = ∅ := by
  ext p
  simp only [mem_rectShape_iff, Finset.notMem_empty, iff_false]
  omega

@[simp]
lemma rectShape_zero_right (n : ℕ) :
    rectShape n 0 = ∅ := by
  ext p
  simp only [mem_rectShape_iff, Finset.notMem_empty, iff_false]
  omega

lemma rectShape_nonempty_iff {n m : ℕ} :
    (rectShape n m).Nonempty ↔ 1 ≤ n ∧ 1 ≤ m := by
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_rectShape_iff] at hp
    omega
  · rintro ⟨hn, hm⟩
    refine ⟨(1, 1), ?_⟩
    rw [mem_rectShape_iff]
    omega

/-- **Nivat's conjecture** (M. Nivat, ICALP 1997 keynote address; see also V. Cyr and B. Kra,
*Nonexpansive $\mathbb{Z}^2$-subdynamics and Nivat's conjecture*, Trans. Amer. Math. Soc. **367**
(2015), 6487–6537): for every finite alphabet $A$, every planar configuration
$c : \mathbb{Z}^2 \to A$, and all $n, m \in \mathbb{N}$, if the rectangular pattern complexity
satisfies $p_c(\{1, \dots, n\} \times \{1, \dots, m\}) \le nm$, then $c$ is periodic. -/
@[expose]
def NivatConjecture : Prop :=
  ∀ (A : Type) [Finite A] (c : ℤ × ℤ → A) (n m : ℕ),
    HasLowComplexityAt c (rectShape n m) → IsPeriodicConfig c

lemma nivatConjecture_def :
    NivatConjecture =
      ∀ (A : Type) [Finite A] (c : ℤ × ℤ → A) (n m : ℕ),
        HasLowComplexityAt c (rectShape n m) → IsPeriodicConfig c :=
  rfl

/-- Because low pattern complexity forces a finite symbol range, Nivat's conjecture for finite
alphabets in `Type` is equivalent to the statement for arbitrary alphabet types `A : Type*`. -/
lemma nivatConjecture_iff_forall_type.{u} :
    NivatConjecture ↔
      ∀ {A : Type u} (c : ℤ × ℤ → A) (n m : ℕ),
        HasLowComplexityAt c (rectShape n m) → IsPeriodicConfig c := by
  constructor
  · intro h A c n m hc
    have hfin : (Set.range c).Finite := hc.finite_range.1
    have : Finite (Set.range c) := hfin.to_subtype
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range c)
    let c₀ : ℤ × ℤ → Fin k := fun p ↦ e ⟨c p, p, rfl⟩
    let ι : Fin k → A := fun i ↦ (e.symm i).1
    have hι : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
    have hcomp : ι ∘ c₀ = c := by
      ext p
      simp [c₀, ι]
    have hc₀ : HasLowComplexityAt c₀ (rectShape n m) := by
      rwa [← hasLowComplexityAt_comp_iff_of_injective hι, hcomp]
    exact hcomp ▸ (h (Fin k) c₀ n m hc₀).comp ι
  · intro h A _ c n m hc
    let up : A → ULift.{u} A := ULift.up
    have hup : Function.Injective up := ULift.up_injective
    have hc' : HasLowComplexityAt (up ∘ c) (rectShape n m) :=
      (hasLowComplexityAt_comp_iff_of_injective hup).mpr hc
    exact (isPeriodicConfig_comp_iff hup).mp (h (up ∘ c) n m hc')

/-- Unconditional $1 \times m$ case of Nivat's conjecture: if a planar configuration
$c : \mathbb{Z}^2 \to A$ has low complexity on the vertical strip $\{1\} \times \{1, \dots, m\}$,
then $c$ is periodic in the vertical direction $(0, 1)$. -/
theorem isPeriodicInDir_vert_of_hasLowComplexityAt_one_left {A : Type*} {c : ℤ × ℤ → A} {m : ℕ}
    (h : HasLowComplexityAt c (rectShape 1 m)) :
    IsPeriodicInDir (0, 1) c := by
  classical
  have hm : 1 ≤ m := (rectShape_nonempty_iff.mp h.nonempty_shape).2
  have hrange : (Set.range c).Finite := h.finite_range.1
  have hfin : ∀ r : ℕ, (shapePatterns c (rectShape 1 r)).Finite :=
    fun r ↦ finite_shapePatterns_of_finite_range hrange (rectShape 1 r)
  let q : ℕ → ℕ := fun r ↦ (shapePatterns c (rectShape 1 r)).ncard
  have hqm : q m ≤ m := by
    have hle := (hasLowComplexityAt_iff_finite_and_ncard_le.mp h).2
    simpa [q] using hle
  have hsub : ∀ r : ℕ, rectShape 1 r ⊆ rectShape 1 (r + 1) := by
    intro r p hp
    rw [mem_rectShape_iff] at hp ⊢
    omega
  have hq_mono : ∀ r : ℕ, q r ≤ q (r + 1) := by
    intro r
    have hmono := patternComplexity_mono c (hsub r)
    rw [patternComplexity_eq_ncard_of_finite (hfin r),
      patternComplexity_eq_ncard_of_finite (hfin (r + 1))] at hmono
    exact Nat.cast_le.mp hmono
  by_cases hq1 : q 1 ≤ 1
  · have hconst : ∀ p : ℤ × ℤ, c p = c 0 := by
      intro p
      let d11 : rectShape 1 1 := ⟨(1, 1), by simp [mem_rectShape_iff]⟩
      let wp : rectShape 1 1 → A := fun d ↦ configTranslate ((1, 1) - p) c d.1
      let w0 : rectShape 1 1 → A := fun d ↦ configTranslate (1, 1) c d.1
      have hwp : wp ∈ shapePatterns c (rectShape 1 1) := ⟨(1, 1) - p, rfl⟩
      have hw0 : w0 ∈ shapePatterns c (rectShape 1 1) := ⟨(1, 1), rfl⟩
      have heq : wp = w0 := by
        by_contra hne
        have hpair : ({wp, w0} : Set (rectShape 1 1 → A)) ⊆ shapePatterns c (rectShape 1 1) := by
          intro x hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : ({wp, w0} : Set (rectShape 1 1 → A)).ncard = 2 := by
          rw [Set.ncard_pair hne]
        have hle2 : 2 ≤ q 1 := hcard2 ▸ Set.ncard_le_ncard hpair (hfin 1)
        omega
      simpa [wp, w0, d11] using congr_fun heq d11
    rw [isPeriodicInDir_iff_exists_nsmul]
    refine ⟨by decide, 1, Nat.one_pos, ?_⟩
    ext p
    rw [configTranslate_apply, hconst (p - _), hconst p]
  · have hq1' : 2 ≤ q 1 := by omega
    have hex_eq : ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ q (r + 1) = q r := by
      by_contra! hne
      have hstep : ∀ k : ℕ, k ≤ m - 1 → 2 + k ≤ q (k + 1) := by
        intro k hk
        induction k with
        | zero => simpa using hq1'
        | succ k ih =>
          have ih' := ih (by omega)
          have hlt : q (k + 1) < q (k + 1 + 1) :=
            lt_of_le_of_ne (hq_mono (k + 1)) (hne (k + 1) (by omega) (by omega)).symm
          omega
      have hm' := hstep (m - 1) le_rfl
      have h1m : m - 1 + 1 = m := by omega
      rw [h1m] at hm'
      omega
    obtain ⟨r, hr1, _, hqr⟩ := hex_eq
    let S₁ := shapePatterns c (rectShape 1 (r + 1))
    let S₀ := shapePatterns c (rectShape 1 r)
    have : Finite S₁ := (hfin (r + 1)).to_subtype
    have : Finite S₀ := (hfin r).to_subtype
    cases nonempty_fintype S₁
    cases nonempty_fintype S₀
    have hcard_eq : Fintype.card S₁ = Fintype.card S₀ := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact hqr
    let pat₀ : ℤ × ℤ → S₀ := fun t ↦ ⟨fun d ↦ configTranslate t c d.1, t, rfl⟩
    let pat₁ : ℤ × ℤ → S₁ := fun t ↦ ⟨fun d ↦ configTranslate t c d.1, t, rfl⟩
    let π : S₁ → S₀ := fun W ↦
      ⟨fun d ↦ W.1 ⟨d.1, hsub r d.2⟩, by
        rcases W.2 with ⟨t, ht⟩
        exact ⟨t, funext fun d ↦ congr_fun ht ⟨d.1, hsub r d.2⟩⟩⟩
    have hπ_surj : Function.Surjective π := by
      rintro ⟨w, t, rfl⟩
      exact ⟨pat₁ t, rfl⟩
    let eCard : S₁ ≃ S₀ := Fintype.equivOfCardEq hcard_eq
    have hcomp_surj : Function.Surjective (π ∘ eCard.symm) :=
      hπ_surj.comp eCard.symm.surjective
    have hcomp_bij : Function.Bijective (π ∘ eCard.symm) :=
      ⟨Finite.injective_iff_surjective.mpr hcomp_surj, hcomp_surj⟩
    have hπ_bij : Function.Bijective π := by
      have heq_fn : π = (π ∘ eCard.symm) ∘ eCard := by
        ext W
        simp
      rw [heq_fn]
      exact hcomp_bij.comp eCard.bijective
    let eπ : S₁ ≃ S₀ := Equiv.ofBijective π hπ_bij
    have hup : ∀ {p : ℤ × ℤ}, p ∈ rectShape 1 r → p + (0, 1) ∈ rectShape 1 (r + 1) := by
      intro p hp
      rw [mem_rectShape_iff] at hp ⊢
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      omega
    let σ : S₁ → S₀ := fun W ↦
      ⟨fun d ↦ W.1 ⟨d.1 + (0, 1), hup d.2⟩, by
        rcases W with ⟨w, t, rfl⟩
        refine ⟨t - (0, 1), funext fun d ↦ ?_⟩
        simp only [configTranslate_apply]
        congr 1
        abel⟩
    let F : S₀ → S₀ := fun w ↦ σ (eπ.symm w)
    have hF_pat : ∀ t : ℤ × ℤ, F (pat₀ t) = pat₀ (t - (0, 1)) := by
      intro t
      have heπ : eπ.symm (pat₀ t) = pat₁ t := eπ.injective (by simp [eπ, π, pat₀, pat₁])
      change σ (eπ.symm (pat₀ t)) = pat₀ (t - (0, 1))
      rw [heπ]
      ext d
      change c ((d.1 + (0, 1)) - t) = c (d.1 - (t - (0, 1)))
      congr 1
      abel
    have hF_surj : Function.Surjective F := by
      rintro ⟨w, t, rfl⟩
      refine ⟨pat₀ (t + (0, 1)), ?_⟩
      change F (pat₀ (t + (0, 1))) = pat₀ t
      rw [hF_pat, add_sub_cancel_right]
    have hF_bij : Function.Bijective F :=
      ⟨Finite.injective_iff_surjective.mpr hF_surj, hF_surj⟩
    let eF : Equiv.Perm S₀ := Equiv.ofBijective F hF_bij
    let N : ℕ := Fintype.card (Equiv.Perm S₀)
    have hN : 0 < N := Fintype.card_pos
    have heF_pow : eF ^ N = 1 := pow_card_eq_one
    have hF_iter : ∀ k : ℕ, ∀ t : ℤ × ℤ, F^[k] (pat₀ t) = pat₀ (t - (k : ℤ) • (0, 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro t
        rw [Function.iterate_succ_apply', ih, hF_pat]
        congr 1
        push_cast
        rw [add_smul, one_smul]
        abel
    have hpat_eq : ∀ t : ℤ × ℤ, pat₀ (t - (N : ℤ) • (0, 1)) = pat₀ t := by
      intro t
      rw [← hF_iter N t]
      change (⇑eF)^[N] (pat₀ t) = pat₀ t
      rw [← Equiv.Perm.coe_pow, heF_pow, Equiv.Perm.coe_one, id_eq]
    have h11 : ((1 : ℤ), (1 : ℤ)) ∈ rectShape 1 r := by
      rw [mem_rectShape_iff]
      omega
    rw [isPeriodicInDir_iff_exists_nsmul]
    refine ⟨by decide, N, hN, ?_⟩
    ext p
    have heval :=
      congr_fun (Subtype.ext_iff.mp (hpat_eq ((1, 1) - p + (N : ℤ) • (0, 1)))) ⟨(1, 1), h11⟩
    change c ((1, 1) - ((1, 1) - p + (N : ℤ) • (0, 1) - (N : ℤ) • (0, 1))) =
      c ((1, 1) - ((1, 1) - p + (N : ℤ) • (0, 1))) at heval
    have hlhs : (1, 1) - ((1, 1) - p + (N : ℤ) • (0, 1) - (N : ℤ) • (0, 1)) = p := by abel
    have hrhs : (1, 1) - ((1, 1) - p + (N : ℤ) • (0, 1)) = p - (N : ℤ) • (0, 1) := by abel
    rw [hlhs, hrhs] at heval
    exact heval.symm

/-- Unconditional $n \times 1$ case of Nivat's conjecture: if a planar configuration
$c : \mathbb{Z}^2 \to A$ has low complexity on the horizontal strip $\{1, \dots, n\} \times \{1\}$,
then $c$ is periodic in the horizontal direction $(1, 0)$. -/
theorem isPeriodicInDir_horiz_of_hasLowComplexityAt_one_right {A : Type*} {c : ℤ × ℤ → A} {n : ℕ}
    (h : HasLowComplexityAt c (rectShape n 1)) :
    IsPeriodicInDir (1, 0) c := by
  let cSwap : ℤ × ℤ → A := fun p ↦ c p.swap
  let eRect : rectShape 1 n ≃ rectShape n 1 :=
    { toFun := fun d ↦
        ⟨d.1.swap, by
          rcases mem_rectShape_iff.mp d.2 with ⟨h1, h2⟩
          exact mem_rectShape_iff.mpr ⟨h2, h1⟩⟩
      invFun := fun d ↦
        ⟨d.1.swap, by
          rcases mem_rectShape_iff.mp d.2 with ⟨h1, h2⟩
          exact mem_rectShape_iff.mpr ⟨h2, h1⟩⟩
      left_inv := fun d ↦ Subtype.ext (Prod.swap_swap d.1)
      right_inv := fun d ↦ Subtype.ext (Prod.swap_swap d.1) }
  let pull : (rectShape n 1 → A) ≃ (rectShape 1 n → A) :=
    Equiv.arrowCongr eRect.symm (Equiv.refl A)
  have himg : pull '' shapePatterns c (rectShape n 1) = shapePatterns cSwap (rectShape 1 n) := by
    ext w
    simp only [Set.mem_image, mem_shapePatterns_iff]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t.swap, funext fun d ↦ rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨fun d ↦ configTranslate t.swap c d.1, ⟨t.swap, rfl⟩, funext fun d ↦ rfl⟩
  have hcomp_eq : patternComplexity cSwap (rectShape 1 n) =
      patternComplexity c (rectShape n 1) := by
    rw [patternComplexity_eq_encard, patternComplexity_eq_encard, ← himg,
      pull.injective.encard_image]
  have hcSwap : HasLowComplexityAt cSwap (rectShape 1 n) := by
    rw [hasLowComplexityAt_iff, hcomp_eq, card_rectShape, one_mul]
    simpa [hasLowComplexityAt_iff, card_rectShape] using h
  have hdir := isPeriodicInDir_vert_of_hasLowComplexityAt_one_left hcSwap
  obtain ⟨_, k, hk, hkc⟩ := isPeriodicInDir_iff_exists_nsmul.mp hdir
  rw [isPeriodicInDir_iff_exists_nsmul]
  refine ⟨by decide, k, hk, ?_⟩
  ext p
  simpa [cSwap, configTranslate_apply] using congr_fun hkc p.swap

lemma isPeriodicConfig_of_hasLowComplexityAt_one_left {A : Type*} {c : ℤ × ℤ → A} {m : ℕ}
    (h : HasLowComplexityAt c (rectShape 1 m)) :
    IsPeriodicConfig c :=
  (isPeriodicInDir_vert_of_hasLowComplexityAt_one_left h).isPeriodicConfig

lemma isPeriodicConfig_of_hasLowComplexityAt_one_right {A : Type*} {c : ℤ × ℤ → A} {n : ℕ}
    (h : HasLowComplexityAt c (rectShape n 1)) :
    IsPeriodicConfig c :=
  (isPeriodicInDir_horiz_of_hasLowComplexityAt_one_right h).isPeriodicConfig

/-- Planar Kronecker-delta impulse configuration taking `true` at $(0, 0)$ and `false` everywhere
else on $\mathbb{Z}^2$. -/
@[expose]
def originImpulseConfig : ℤ × ℤ → Bool :=
  fun p ↦ decide (p = (0, 0))

lemma originImpulseConfig_def :
    originImpulseConfig = fun p ↦ decide (p = (0, 0)) :=
  rfl

@[grind =]
lemma originImpulseConfig_apply (p : ℤ × ℤ) :
    originImpulseConfig p = decide (p = (0, 0)) :=
  rfl

/-- The planar impulse configuration at the origin is not periodic. -/
theorem not_isPeriodicConfig_originImpulseConfig :
    ¬ IsPeriodicConfig originImpulseConfig := by
  rintro ⟨t, ht, htc⟩
  have h0 := congr_fun htc 0
  simp only [configTranslate_apply, zero_sub, originImpulseConfig_apply,
    Prod.mk_zero_zero, decide_eq_decide] at h0
  exact ht (neg_eq_zero.mp (h0.mpr trivial))

/-- For all $n, m \in \mathbb{N}$, the $n \times m$ rectangular pattern complexity of
`originImpulseConfig` is $nm + 1$. -/
theorem patternComplexity_originImpulseConfig_rectShape (n m : ℕ) :
    patternComplexity originImpulseConfig (rectShape n m) = ((n * m + 1 : ℕ) : ℕ∞) := by
  let D := rectShape n m
  let pat : (ℤ × ℤ) → (D → Bool) := fun t d ↦ configTranslate t originImpulseConfig d.1
  let z : D → Bool := fun _ ↦ false
  have hpat_apply : ∀ (t : ℤ × ℤ) (d : D), pat t d = decide (d.1 = t) := by
    intro t d
    simp [pat, originImpulseConfig_apply, Prod.mk_zero_zero, sub_eq_zero]
  have h_out : ∀ {t : ℤ × ℤ}, t ∉ D → pat t = z := by
    intro t ht
    ext d
    rw [hpat_apply]
    simp only [z, decide_eq_false_iff_not]
    rintro rfl
    exact ht d.2
  have hz_not_mem : z ∉ pat '' (D : Set (ℤ × ℤ)) := by
    rintro ⟨t, ht, htz⟩
    have hval := congr_fun htz ⟨t, ht⟩
    rw [hpat_apply] at hval
    simp [z] at hval
  have hinj : Set.InjOn pat (D : Set (ℤ × ℤ)) := by
    intro t₁ ht₁ t₂ _ h12
    have hval := congr_fun h12 ⟨t₁, ht₁⟩
    simpa [hpat_apply] using hval.symm
  have hshape : shapePatterns originImpulseConfig D = insert z (pat '' (D : Set (ℤ × ℤ))) := by
    ext w
    simp only [mem_shapePatterns_iff, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t ∈ D
      · exact Or.inr ⟨t, ht, rfl⟩
      · exact Or.inl (h_out ht)
    · rintro (rfl | ⟨t, _, rfl⟩)
      · have h00 : ((0 : ℤ), (0 : ℤ)) ∉ D := by simp [D, mem_rectShape_iff]
        exact ⟨(0, 0), h_out h00⟩
      · exact ⟨t, rfl⟩
  rw [patternComplexity_eq_encard, hshape, Set.encard_insert_of_notMem hz_not_mem,
    hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, card_rectShape]
  norm_cast

/-- For every $n, m \in \mathbb{N}$, `originImpulseConfig` does not have low pattern complexity on
`rectShape n m`. -/
theorem not_hasLowComplexityAt_originImpulseConfig_rectShape (n m : ℕ) :
    ¬ HasLowComplexityAt originImpulseConfig (rectShape n m) := by
  rw [hasLowComplexityAt_iff, patternComplexity_originImpulseConfig_rectShape n m, card_rectShape]
  norm_cast
  omega

/-- Planar horizontal stripe configuration taking `true` on the horizontal axis $y = 0$ and
`false` everywhere else. -/
@[expose]
def horizStripeConfig : ℤ × ℤ → Bool :=
  fun p ↦ decide (p.2 = 0)

lemma horizStripeConfig_def :
    horizStripeConfig = fun p ↦ decide (p.2 = 0) :=
  rfl

@[grind =]
lemma horizStripeConfig_apply (p : ℤ × ℤ) :
    horizStripeConfig p = decide (p.2 = 0) :=
  rfl

/-- The horizontal stripe configuration is periodic in the horizontal direction $(1, 0)$. -/
theorem isPeriodicInDir_horizStripeConfig :
    IsPeriodicInDir (1, 0) horizStripeConfig := by
  refine ⟨by decide, (1, 0), by decide, .refl _, ?_⟩
  ext p
  simp [horizStripeConfig_apply]

/-- The horizontal stripe configuration is not two-periodic. -/
theorem not_isTwoPeriodicConfig_horizStripeConfig :
    ¬ IsTwoPeriodicConfig horizStripeConfig := by
  intro htwo
  obtain ⟨k, hk, _, hky⟩ := htwo.exists_axis_periods
  have h0 := congr_fun hky (0, 0)
  simp only [configTranslate_apply, horizStripeConfig_apply, Prod.snd_sub, zero_sub,
    neg_eq_zero, decide_eq_decide] at h0
  have hk0 : (k : ℤ) = 0 := h0.mpr trivial
  omega

/-- The horizontal stripe configuration is one-periodic. -/
theorem isOnePeriodicConfig_horizStripeConfig :
    IsOnePeriodicConfig horizStripeConfig :=
  ⟨isPeriodicInDir_horizStripeConfig.isPeriodicConfig, not_isTwoPeriodicConfig_horizStripeConfig⟩

end NivatConjectureAndBenchmarks

end PaperLib.SymbolicDynamics
