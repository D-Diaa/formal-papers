module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cube Windows and Multidimensional Upper Banach Density on `ℤ^N`

Symmetric cube windows $F_n = [-n, n]^N \subset \mathbb{Z}^N$, shifted cube-window densities,
sequential upper densities, and the multidimensional upper Banach density $d^*(E)$ of arbitrary
subsets $E \subseteq \mathbb{Z}^N$ without decidability assumptions in signatures:
$$d^*(E) = \sup \left\{ \limsup_{n \to \infty} \frac{|E \cap (F_n + a_n)|}{|F_n|}
  \;\middle|\; (a_n)_{n \in \mathbb{N}} \text{ a sequence in } \mathbb{Z}^N \right\}.$$

Every totalized Mathlib operation is explicitly guarded: $|F_n| = (2n + 1)^N > 0$ for all
$N, n \in \mathbb{N}$; `Filter.limsup` is paired with explicit `Filter.IsBoundedUnder` and
`Filter.IsCoboundedUnder` witnesses on $[0, 1]$; and `sSup` over shift sequences is paired with
explicit `BddAbove` and `Nonempty` witnesses.

## Main declarations

- `Dynamics.cubeWindow`, `Dynamics.mem_cubeWindow_iff`, `Dynamics.zero_mem_cubeWindow`,
  `Dynamics.neg_mem_cubeWindow`, `Dynamics.card_cubeWindow`, `Dynamics.card_cubeWindow_pos`,
  `Dynamics.cubeWindow_nonempty`: symmetric cube windows $[-n, n]^N \subset \mathbb{Z}^N$.
- `Dynamics.cubeDensity`, `Dynamics.cubeDensity_def`, `Dynamics.cubeDensity_nonneg`,
  `Dynamics.cubeDensity_le_one`, `Dynamics.cubeDensity_mono`, `Dynamics.cubeDensity_empty`,
  `Dynamics.cubeDensity_univ`, `Dynamics.cubeDensity_vadd`,
  `Dynamics.cubeDensity_sub_singleton`, `Dynamics.cubeDensity_neg`: shifted cube densities.
- `Dynamics.seqUpperDensity`, `Dynamics.seqUpperDensity_def`, `Dynamics.seqUpperDensity_nonneg`,
  `Dynamics.seqUpperDensity_le_one`, `Dynamics.seqUpperDensity_mono`,
  `Dynamics.upperBanachDensityZN`, `Dynamics.upperBanachDensityZN_def`,
  `Dynamics.upperBanachDensityZN_nonneg`, `Dynamics.upperBanachDensityZN_le_one`,
  `Dynamics.upperBanachDensityZN_mono`, `Dynamics.upperBanachDensityZN_le_iff`,
  `Dynamics.upperBanachDensityZN_empty`, `Dynamics.upperBanachDensityZN_univ`,
  `Dynamics.upperBanachDensityZN_vadd`, `Dynamics.upperBanachDensityZN_sub_singleton`,
  `Dynamics.upperBanachDensityZN_neg`,
  `Dynamics.limsup_cubeDensity_zero_le_upperBanachDensityZN`,
  `Dynamics.nonempty_of_upperBanachDensityZN_pos`,
  `Dynamics.upperBanachDensityZN_eq_zero_of_finite`: sequential upper density and upper Banach
  density on $\mathbb{Z}^N$.
- `Dynamics.piSet`, `Dynamics.mem_piSet_iff`, `Dynamics.upperBanachDensityZN_piSet_ge`,
  `Dynamics.upperBanachDensityZN_piSet_pos`: Cartesian power sets $E_0^N \subseteq \mathbb{Z}^N$
  and the product density lower bound $d^*(E_0)^N \le d^*(E_0^N)$.
- `Dynamics.evenCoordSet`, `Dynamics.mem_evenCoordSet_iff`,
  `Dynamics.upperBanachDensityZN_singleton_zero`, `Dynamics.upperBanachDensityZN_evenCoordSet_pos`,
  `Dynamics.upperBanachDensityZN_evenCoordSet_lt_one`,
  `Dynamics.exists_upperBanachDensityZN_eq_one`, `Dynamics.exists_upperBanachDensityZN_eq_zero`,
  `Dynamics.exists_upperBanachDensityZN_between`: extremal and intermediate `[Nontrivial]`
  separation witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace Dynamics

section CubeWindow

/-- The symmetric integer cube window $F_n = [-n, n]^N \subset \mathbb{Z}^N$. -/
def cubeWindow (N n : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

lemma cubeWindow_def (N n : ℕ) :
    cubeWindow N n = Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
  rfl

@[simp, grind =]
lemma mem_cubeWindow_iff {N n : ℕ} {x : Fin N → ℤ} :
    x ∈ cubeWindow N n ↔ ∀ i : Fin N, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [cubeWindow_def, Fintype.mem_piFinset, Finset.mem_Icc]

lemma zero_mem_cubeWindow (N n : ℕ) : (0 : Fin N → ℤ) ∈ cubeWindow N n :=
  mem_cubeWindow_iff.mpr fun _ ↦ by simp

lemma neg_mem_cubeWindow {N n : ℕ} {x : Fin N → ℤ} (hx : x ∈ cubeWindow N n) :
    -x ∈ cubeWindow N n :=
  mem_cubeWindow_iff.mpr fun i ↦
    ⟨neg_le_neg (mem_cubeWindow_iff.mp hx i).2,
      by simpa using neg_le_neg (mem_cubeWindow_iff.mp hx i).1⟩

lemma neg_mem_cubeWindow_iff {N n : ℕ} {x : Fin N → ℤ} :
    -x ∈ cubeWindow N n ↔ x ∈ cubeWindow N n :=
  ⟨fun hx ↦ by simpa using neg_mem_cubeWindow hx, neg_mem_cubeWindow⟩

@[simp, grind =]
lemma card_cubeWindow (N n : ℕ) : (cubeWindow N n).card = (2 * n + 1) ^ N := by
  rw [cubeWindow_def, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1; omega

lemma card_cubeWindow_pos (N n : ℕ) : 0 < (cubeWindow N n).card := by
  rw [card_cubeWindow]; positivity

lemma cubeWindow_nonempty (N n : ℕ) : (cubeWindow N n).Nonempty :=
  ⟨0, zero_mem_cubeWindow N n⟩

lemma cubeWindow_mono {N m n : ℕ} (h : m ≤ n) :
    cubeWindow N m ⊆ cubeWindow N n := fun _ hx ↦
  mem_cubeWindow_iff.mpr fun i ↦
    ⟨(neg_le_neg (Nat.cast_le.mpr h)).trans (mem_cubeWindow_iff.mp hx i).1,
      (mem_cubeWindow_iff.mp hx i).2.trans (Nat.cast_le.mpr h)⟩

end CubeWindow

section CubeDensity

private lemma sub_singleton_eq_neg_vadd {N : ℕ} (E : Set (Fin N → ℤ)) (b : Fin N → ℤ) :
    E - {b} = (-b) +ᵥ E := by
  ext x
  simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_neg]
  constructor
  · rintro ⟨_, hy, _, rfl, rfl⟩
    convert hy using 1; abel
  · exact fun hx ↦ ⟨b + x, hx, b, rfl, by abel⟩

/-- The density of $E \subseteq \mathbb{Z}^N$ inside the shifted cube window $F_n + a$, namely
$|E \cap (F_n + a)| / |F_n| = |\{x \in F_n \mid x + a \in E\}| / |F_n|$. -/
noncomputable def cubeDensity {N : ℕ} (E : Set (Fin N → ℤ)) (n : ℕ)
    (a : Fin N → ℤ) : ℝ := by
  classical
  exact (((cubeWindow N n).filter (fun x ↦ x + a ∈ E)).card : ℝ) /
    ((cubeWindow N n).card : ℝ)

lemma cubeDensity_def {N : ℕ} (E : Set (Fin N → ℤ)) (n : ℕ) (a : Fin N → ℤ)
    [DecidablePred fun x ↦ x + a ∈ E] :
    cubeDensity E n a =
      (((cubeWindow N n).filter (fun x ↦ x + a ∈ E)).card : ℝ) /
        ((cubeWindow N n).card : ℝ) := by
  classical
  simp only [cubeDensity]; congr 1; norm_cast; congr 1; ext x; simp

lemma card_cubeWindow_pos_real (N n : ℕ) : (0 : ℝ) < ((cubeWindow N n).card : ℝ) :=
  Nat.cast_pos.mpr (card_cubeWindow_pos N n)

lemma cubeDensity_nonneg {N : ℕ} (E : Set (Fin N → ℤ)) (n : ℕ) (a : Fin N → ℤ) :
    0 ≤ cubeDensity E n a := by
  classical
  rw [cubeDensity_def]; positivity

lemma cubeDensity_le_one {N : ℕ} (E : Set (Fin N → ℤ)) (n : ℕ) (a : Fin N → ℤ) :
    cubeDensity E n a ≤ 1 := by
  classical
  rw [cubeDensity_def, div_le_one (card_cubeWindow_pos_real N n)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

lemma cubeDensity_mono {N : ℕ} {E₁ E₂ : Set (Fin N → ℤ)} (h : E₁ ⊆ E₂)
    (n : ℕ) (a : Fin N → ℤ) : cubeDensity E₁ n a ≤ cubeDensity E₂ n a := by
  classical
  rw [cubeDensity_def, cubeDensity_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card fun _ hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩))
    (card_cubeWindow_pos_real N n).le

@[simp, grind =]
lemma cubeDensity_empty {N : ℕ} (n : ℕ) (a : Fin N → ℤ) :
    cubeDensity (∅ : Set (Fin N → ℤ)) n a = 0 := by
  classical
  rw [cubeDensity_def]; simp

@[simp, grind =]
lemma cubeDensity_univ {N : ℕ} (n : ℕ) (a : Fin N → ℤ) :
    cubeDensity (Set.univ : Set (Fin N → ℤ)) n a = 1 := by
  classical
  rw [cubeDensity_def, Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _),
    div_self (card_cubeWindow_pos_real N n).ne']

lemma cubeDensity_vadd {N : ℕ} (E : Set (Fin N → ℤ)) (b : Fin N → ℤ)
    (n : ℕ) (a : Fin N → ℤ) : cubeDensity (b +ᵥ E) n a = cubeDensity E n (a - b) := by
  classical
  rw [cubeDensity_def, cubeDensity_def]
  congr 1; norm_cast; congr 1; ext x
  simp only [Finset.mem_filter, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  exact ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, by convert hm using 1; abel⟩,
    fun ⟨hx, hm⟩ ↦ ⟨hx, by convert hm using 1; abel⟩⟩

lemma cubeDensity_sub_singleton {N : ℕ} (E : Set (Fin N → ℤ)) (b : Fin N → ℤ)
    (n : ℕ) (a : Fin N → ℤ) : cubeDensity (E - {b}) n a = cubeDensity E n (a + b) := by
  rw [sub_singleton_eq_neg_vadd, cubeDensity_vadd, sub_neg_eq_add]

lemma cubeDensity_neg {N : ℕ} (E : Set (Fin N → ℤ)) (n : ℕ) (a : Fin N → ℤ) :
    cubeDensity (-E) n a = cubeDensity E n (-a) := by
  classical
  rw [cubeDensity_def, cubeDensity_def]; congr 1; norm_cast
  refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨neg_mem_cubeWindow hx.1, by convert Set.mem_neg.mp hx.2 using 1; abel⟩
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨-y, Finset.mem_filter.mpr ⟨neg_mem_cubeWindow hy.1, ?_⟩, neg_neg y⟩
    exact Set.mem_neg.mpr (by convert hy.2 using 1; abel)

lemma isBoundedUnder_cubeDensity {N : ℕ} (E : Set (Fin N → ℤ)) (a : ℕ → Fin N → ℤ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ cubeDensity E n (a n)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ cubeDensity_le_one E n (a n)⟩

lemma isCoboundedUnder_cubeDensity {N : ℕ} (E : Set (Fin N → ℤ)) (a : ℕ → Fin N → ℤ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ cubeDensity E n (a n)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ cubeDensity_nonneg E n (a n)

end CubeDensity

section UpperBanachDensity

/-- The upper density of $E \subseteq \mathbb{Z}^N$ along a sequence of cube centers
$a : \mathbb{N} \to \mathbb{Z}^N$, defined as
$\limsup_{n \to \infty} |E \cap (F_n + a_n)| / |F_n|$. -/
noncomputable def seqUpperDensity {N : ℕ} (E : Set (Fin N → ℤ))
    (a : ℕ → Fin N → ℤ) : ℝ :=
  Filter.limsup (fun n ↦ cubeDensity E n (a n)) Filter.atTop

lemma seqUpperDensity_def {N : ℕ} (E : Set (Fin N → ℤ)) (a : ℕ → Fin N → ℤ) :
    seqUpperDensity E a = Filter.limsup (fun n ↦ cubeDensity E n (a n)) Filter.atTop :=
  rfl

lemma seqUpperDensity_nonneg {N : ℕ} (E : Set (Fin N → ℤ)) (a : ℕ → Fin N → ℤ) :
    0 ≤ seqUpperDensity E a :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall fun n ↦ cubeDensity_nonneg E n (a n))
    (isBoundedUnder_cubeDensity E a)

lemma seqUpperDensity_le_one {N : ℕ} (E : Set (Fin N → ℤ)) (a : ℕ → Fin N → ℤ) :
    seqUpperDensity E a ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_cubeDensity E a)
    (Filter.Eventually.of_forall fun n ↦ cubeDensity_le_one E n (a n))

lemma seqUpperDensity_mono {N : ℕ} {E₁ E₂ : Set (Fin N → ℤ)} (h : E₁ ⊆ E₂)
    (a : ℕ → Fin N → ℤ) : seqUpperDensity E₁ a ≤ seqUpperDensity E₂ a :=
  Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun n ↦ cubeDensity_mono h n (a n))
    (isCoboundedUnder_cubeDensity E₁ a) (isBoundedUnder_cubeDensity E₂ a)

@[simp, grind =]
lemma seqUpperDensity_empty {N : ℕ} (a : ℕ → Fin N → ℤ) :
    seqUpperDensity (∅ : Set (Fin N → ℤ)) a = 0 := by
  simp [seqUpperDensity_def]

@[simp, grind =]
lemma seqUpperDensity_univ {N : ℕ} (a : ℕ → Fin N → ℤ) :
    seqUpperDensity (Set.univ : Set (Fin N → ℤ)) a = 1 := by
  simp [seqUpperDensity_def]

/-- The multidimensional upper Banach density of $E \subseteq \mathbb{Z}^N$:
$$d^*(E) = \sup \left\{ \limsup_{n \to \infty} \frac{|E \cap (F_n + a_n)|}{|F_n|}
  \;\middle|\; a : \mathbb{N} \to \mathbb{Z}^N \right\}.$$ -/
noncomputable def upperBanachDensityZN {N : ℕ} (E : Set (Fin N → ℤ)) : ℝ :=
  sSup {r : ℝ | ∃ a : ℕ → Fin N → ℤ, seqUpperDensity E a = r}

lemma upperBanachDensityZN_def {N : ℕ} (E : Set (Fin N → ℤ)) :
    upperBanachDensityZN E =
      sSup {r : ℝ | ∃ a : ℕ → Fin N → ℤ, seqUpperDensity E a = r} :=
  rfl

lemma bddAbove_seqUpperDensity_range {N : ℕ} (E : Set (Fin N → ℤ)) :
    BddAbove {r : ℝ | ∃ a : ℕ → Fin N → ℤ, seqUpperDensity E a = r} :=
  ⟨1, by rintro r ⟨a, rfl⟩; exact seqUpperDensity_le_one E a⟩

lemma nonempty_seqUpperDensity_range {N : ℕ} (E : Set (Fin N → ℤ)) :
    {r : ℝ | ∃ a : ℕ → Fin N → ℤ, seqUpperDensity E a = r}.Nonempty :=
  ⟨seqUpperDensity E 0, 0, rfl⟩

lemma seqUpperDensity_le_upperBanachDensityZN {N : ℕ} (E : Set (Fin N → ℤ))
    (a : ℕ → Fin N → ℤ) : seqUpperDensity E a ≤ upperBanachDensityZN E :=
  le_csSup (bddAbove_seqUpperDensity_range E) ⟨a, rfl⟩

lemma upperBanachDensityZN_le_iff {N : ℕ} (E : Set (Fin N → ℤ)) {c : ℝ} :
    upperBanachDensityZN E ≤ c ↔ ∀ a : ℕ → Fin N → ℤ, seqUpperDensity E a ≤ c :=
  ⟨fun h a ↦ (seqUpperDensity_le_upperBanachDensityZN E a).trans h,
    fun h ↦ csSup_le (nonempty_seqUpperDensity_range E) (by rintro _ ⟨a, rfl⟩; exact h a)⟩

/-- Upper Banach density is nonnegative for every $E \subseteq \mathbb{Z}^N$. -/
theorem upperBanachDensityZN_nonneg {N : ℕ} (E : Set (Fin N → ℤ)) :
    0 ≤ upperBanachDensityZN E :=
  (seqUpperDensity_nonneg E 0).trans (seqUpperDensity_le_upperBanachDensityZN E 0)

/-- Upper Banach density is at most $1$ for every $E \subseteq \mathbb{Z}^N$. -/
theorem upperBanachDensityZN_le_one {N : ℕ} (E : Set (Fin N → ℤ)) :
    upperBanachDensityZN E ≤ 1 :=
  (upperBanachDensityZN_le_iff E).mpr fun a ↦ seqUpperDensity_le_one E a

/-- Monotonicity of upper Banach density under set inclusion. -/
theorem upperBanachDensityZN_mono {N : ℕ} {E₁ E₂ : Set (Fin N → ℤ)} (h : E₁ ⊆ E₂) :
    upperBanachDensityZN E₁ ≤ upperBanachDensityZN E₂ :=
  (upperBanachDensityZN_le_iff E₁).mpr fun a ↦
    (seqUpperDensity_mono h a).trans (seqUpperDensity_le_upperBanachDensityZN E₂ a)

/-- The empty subset of $\mathbb{Z}^N$ has upper Banach density $0$. -/
@[simp, grind =]
theorem upperBanachDensityZN_empty {N : ℕ} :
    upperBanachDensityZN (∅ : Set (Fin N → ℤ)) = 0 :=
  le_antisymm ((upperBanachDensityZN_le_iff ∅).mpr fun _ ↦ by simp)
    (upperBanachDensityZN_nonneg ∅)

/-- The full lattice $\mathbb{Z}^N$ has upper Banach density $1$. -/
@[simp, grind =]
theorem upperBanachDensityZN_univ {N : ℕ} :
    upperBanachDensityZN (Set.univ : Set (Fin N → ℤ)) = 1 :=
  le_antisymm (upperBanachDensityZN_le_one Set.univ)
    (by simpa using seqUpperDensity_le_upperBanachDensityZN (Set.univ : Set (Fin N → ℤ)) 0)

/-- Translation invariance of upper Banach density: $d^*(b + E) = d^*(E)$ for all
$b \in \mathbb{Z}^N$. -/
@[simp]
theorem upperBanachDensityZN_vadd {N : ℕ} (E : Set (Fin N → ℤ)) (b : Fin N → ℤ) :
    upperBanachDensityZN (b +ᵥ E) = upperBanachDensityZN E := by
  refine le_antisymm ?_ ?_
  · refine (upperBanachDensityZN_le_iff (b +ᵥ E)).mpr fun a ↦ ?_
    have hseq : seqUpperDensity (b +ᵥ E) a = seqUpperDensity E (fun n ↦ a n - b) := by
      simp only [seqUpperDensity_def, cubeDensity_vadd]
    rw [hseq]
    exact seqUpperDensity_le_upperBanachDensityZN E (fun n ↦ a n - b)
  · refine (upperBanachDensityZN_le_iff E).mpr fun a ↦ ?_
    have hseq : seqUpperDensity E a = seqUpperDensity (b +ᵥ E) (fun n ↦ a n + b) := by
      simp only [seqUpperDensity_def, cubeDensity_vadd, add_sub_cancel_right]
    rw [hseq]
    exact seqUpperDensity_le_upperBanachDensityZN (b +ᵥ E) (fun n ↦ a n + b)

/-- Translation invariance in difference form: $d^*(E - \{b\}) = d^*(E)$ for all
$b \in \mathbb{Z}^N$. -/
theorem upperBanachDensityZN_sub_singleton {N : ℕ} (E : Set (Fin N → ℤ)) (b : Fin N → ℤ) :
    upperBanachDensityZN (E - {b}) = upperBanachDensityZN E := by
  rw [sub_singleton_eq_neg_vadd, upperBanachDensityZN_vadd]

/-- Reflection invariance of upper Banach density: $d^*(-E) = d^*(E)$. -/
@[simp]
theorem upperBanachDensityZN_neg {N : ℕ} (E : Set (Fin N → ℤ)) :
    upperBanachDensityZN (-E) = upperBanachDensityZN E := by
  refine le_antisymm ?_ ?_
  · refine (upperBanachDensityZN_le_iff (-E)).mpr fun a ↦ ?_
    have hseq : seqUpperDensity (-E) a = seqUpperDensity E (fun n ↦ -a n) := by
      simp only [seqUpperDensity_def, cubeDensity_neg]
    rw [hseq]
    exact seqUpperDensity_le_upperBanachDensityZN E (fun n ↦ -a n)
  · refine (upperBanachDensityZN_le_iff E).mpr fun a ↦ ?_
    have hseq : seqUpperDensity E a = seqUpperDensity (-E) (fun n ↦ -a n) := by
      simp only [seqUpperDensity_def, cubeDensity_neg, neg_neg]
    rw [hseq]
    exact seqUpperDensity_le_upperBanachDensityZN (-E) (fun n ↦ -a n)

/-- The centered upper density along $a_n = 0$ is at most the upper Banach density:
$\limsup_{n \to \infty} |E \cap F_n| / |F_n| \le d^*(E)$. -/
theorem limsup_cubeDensity_zero_le_upperBanachDensityZN {N : ℕ} (E : Set (Fin N → ℤ)) :
    Filter.limsup (fun n ↦ cubeDensity E n 0) Filter.atTop ≤ upperBanachDensityZN E :=
  seqUpperDensity_le_upperBanachDensityZN E 0

/-- Every subset of $\mathbb{Z}^N$ with strictly positive upper Banach density is nonempty. -/
theorem nonempty_of_upperBanachDensityZN_pos {N : ℕ} {E : Set (Fin N → ℤ)}
    (hE : 0 < upperBanachDensityZN E) : E.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, upperBanachDensityZN_empty] at hE
  exact lt_irrefl 0 hE

private lemma tendsto_const_div_two_mul_add_one (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦ c / ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp (Filter.tendsto_add_atTop_nat 1))
  dsimp only [Function.comp_def]
  refine div_le_div_of_nonneg_left hc (by positivity) ?_
  exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)

/-- Every finite subset of $\mathbb{Z}^N$ has upper Banach density $0$ whenever $N \ge 1$. -/
theorem upperBanachDensityZN_eq_zero_of_finite {N : ℕ} (hN : 0 < N) {E : Set (Fin N → ℤ)}
    (hE : E.Finite) : upperBanachDensityZN E = 0 := by
  classical
  refine le_antisymm ((upperBanachDensityZN_le_iff E).mpr fun a ↦ ?_)
    (upperBanachDensityZN_nonneg E)
  have hlim : Filter.Tendsto (fun n ↦ cubeDensity E n (a n)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ cubeDensity_nonneg E n (a n)) (fun n ↦ ?_)
      (tendsto_const_div_two_mul_add_one (hE.toFinset.card : ℝ) (Nat.cast_nonneg _))
    rw [cubeDensity_def, card_cubeWindow]
    have hcard : ((cubeWindow N n).filter (fun x ↦ x + a n ∈ E)).card ≤ hE.toFinset.card := by
      calc ((cubeWindow N n).filter (fun x ↦ x + a n ∈ E)).card
          = (((cubeWindow N n).filter (fun x ↦ x + a n ∈ E)).image (fun x ↦ x + a n)).card :=
            (Finset.card_image_of_injective _ (add_left_injective (a n))).symm
        _ ≤ hE.toFinset.card := Finset.card_le_card fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            exact hE.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    have hpow : 2 * n + 1 ≤ (2 * n + 1) ^ N := Nat.le_self_pow hN.ne' (2 * n + 1)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (Nat.cast_le.mpr hpow))
  rw [seqUpperDensity_def, hlim.limsup_eq]

end UpperBanachDensity

section CartesianProduct

/-- The $N$-fold Cartesian power $E_0^N = \{x \in \mathbb{Z}^N \mid \forall i, x_i \in E_0\}$ of a
subset $E_0 \subseteq \mathbb{Z}$. -/
def piSet (N : ℕ) (E₀ : Set ℤ) : Set (Fin N → ℤ) :=
  {x | ∀ i : Fin N, x i ∈ E₀}

lemma piSet_def (N : ℕ) (E₀ : Set ℤ) : piSet N E₀ = {x | ∀ i : Fin N, x i ∈ E₀} := rfl

@[simp, grind =]
lemma mem_piSet_iff {N : ℕ} {E₀ : Set ℤ} {x : Fin N → ℤ} :
    x ∈ piSet N E₀ ↔ ∀ i : Fin N, x i ∈ E₀ :=
  Iff.rfl

lemma cubeDensity_piSet_const (N : ℕ) (E₀ : Set ℤ) (n : ℕ) (c : ℤ) :
    cubeDensity (piSet N E₀) n (fun _ ↦ c) =
      (cubeDensity (piSet 1 E₀) n (fun _ ↦ c)) ^ N := by
  classical
  rw [cubeDensity_def, cubeDensity_def]
  let S : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ t + c ∈ E₀)
  have hfilter : ∀ M : ℕ,
      (cubeWindow M n).filter (fun x ↦ x + (fun _ ↦ c) ∈ piSet M E₀) =
        Fintype.piFinset (fun _ : Fin M ↦ S) := fun M ↦ by
    ext x
    simp only [S, Finset.mem_filter, mem_cubeWindow_iff, mem_piSet_iff, Pi.add_apply,
      Fintype.mem_piFinset, Finset.mem_Icc]
    exact forall_and.symm
  rw [hfilter N, hfilter 1, Fintype.card_piFinset_const, Fintype.card_piFinset_const, pow_one,
    card_cubeWindow, card_cubeWindow, pow_one]
  push_cast; rw [div_pow]

private lemma pow_le_of_forall_lt {d y : ℝ} (hd : 0 < d) (N : ℕ)
    (h : ∀ r : ℝ, 0 ≤ r → r < d → r ^ N ≤ y) : d ^ N ≤ y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ N) d := (continuous_pow N).continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let r : ℝ := max 0 (d - δ / 2)
  have hrd : r < d := max_lt hd (by linarith)
  have hdist : dist r d < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrd), neg_sub]
    have hle : d - δ / 2 ≤ r := le_max_right _ _
    linarith
  have hpow_dist : dist (r ^ N) (d ^ N) < ε := hδ hdist
  rw [Real.dist_eq] at hpow_dist
  have habs := (abs_lt.mp hpow_dist).1
  have hle_y : r ^ N ≤ y := h r (le_max_left _ _) hrd
  linarith

private lemma limsup_pow_ge_pow_limsup {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu1 : ∀ n, u n ≤ 1) (N : ℕ) :
    (Filter.limsup u Filter.atTop) ^ N ≤ Filter.limsup (fun n ↦ (u n) ^ N) Filter.atTop := by
  have hbu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨1, hu1⟩
  have hcu : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hu0
  have hbpow : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ (u n) ^ N) :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ pow_le_one₀ (hu0 n) (hu1 n)⟩
  set L : ℝ := Filter.limsup u Filter.atTop
  have hL0 : 0 ≤ L := Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hu0) hbu
  rcases eq_or_lt_of_le hL0 with hL_zero | hL_pos
  · rw [← hL_zero]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [zero_pow hN]
      exact Filter.le_limsup_of_frequently_le
        (Filter.Frequently.of_forall fun n ↦ pow_nonneg (hu0 n) N) hbpow
  · refine pow_le_of_forall_lt hL_pos N fun r hr0 hrL ↦ ?_
    exact Filter.le_limsup_of_frequently_le
      ((Filter.frequently_lt_of_lt_limsup hcu hrL).mono fun _ hn ↦ pow_le_pow_left₀ hr0 hn.le N)
      hbpow

/-- Cartesian power lower bound for upper Banach density:
$d^*(E_0)^N \le d^*(E_0^N)$ for every $E_0 \subseteq \mathbb{Z}$ and $N \in \mathbb{N}$. -/
theorem upperBanachDensityZN_piSet_ge (N : ℕ) (E₀ : Set ℤ) :
    (upperBanachDensityZN (piSet 1 E₀)) ^ N ≤ upperBanachDensityZN (piSet N E₀) := by
  have hseq_bound : ∀ a : ℕ → Fin 1 → ℤ,
      (seqUpperDensity (piSet 1 E₀) a) ^ N ≤ upperBanachDensityZN (piSet N E₀) := fun a ↦ by
    let b : ℕ → Fin N → ℤ := fun n _ ↦ a n 0
    have hcongr : (fun n ↦ cubeDensity (piSet 1 E₀) n (a n)) =
        (fun n ↦ cubeDensity (piSet 1 E₀) n (fun _ ↦ a n 0)) := by
      funext n; congr 1; funext i; rw [Fin.eq_zero i]
    have hpow : (seqUpperDensity (piSet 1 E₀) a) ^ N ≤ seqUpperDensity (piSet N E₀) b := by
      rw [seqUpperDensity_def, seqUpperDensity_def, hcongr]
      have hpoint : (fun n ↦ cubeDensity (piSet N E₀) n (b n)) =
          (fun n ↦ (cubeDensity (piSet 1 E₀) n (fun _ ↦ a n 0)) ^ N) := by
        funext n; exact cubeDensity_piSet_const N E₀ n (a n 0)
      rw [hpoint]
      exact limsup_pow_ge_pow_limsup
        (fun n ↦ cubeDensity_nonneg _ n _) (fun n ↦ cubeDensity_le_one _ n _) N
    exact hpow.trans (seqUpperDensity_le_upperBanachDensityZN (piSet N E₀) b)
  rcases eq_or_lt_of_le (upperBanachDensityZN_nonneg (piSet 1 E₀)) with hzero | hpos
  · rw [← hzero]
    rcases eq_or_ne N 0 with rfl | hN
    · simpa using hseq_bound 0
    · rw [zero_pow hN]; exact upperBanachDensityZN_nonneg _
  · refine pow_le_of_forall_lt hpos N fun r hr0 hrd ↦ ?_
    obtain ⟨s, ⟨a, rfl⟩, hrs⟩ :=
      exists_lt_of_lt_csSup (nonempty_seqUpperDensity_range (piSet 1 E₀)) hrd
    exact (pow_le_pow_left₀ hr0 hrs.le N).trans (hseq_bound a)

/-- If $E_0 \subseteq \mathbb{Z}$ has positive upper Banach density, then its $N$-fold Cartesian
power $E_0^N \subseteq \mathbb{Z}^N$ also has positive upper Banach density. -/
theorem upperBanachDensityZN_piSet_pos {N : ℕ} {E₀ : Set ℤ}
    (hE₀ : 0 < upperBanachDensityZN (piSet 1 E₀)) :
    0 < upperBanachDensityZN (piSet N E₀) :=
  lt_of_lt_of_le (pow_pos hE₀ N) (upperBanachDensityZN_piSet_ge N E₀)

end CartesianProduct

section SeparationWitnesses

/-- The subset of $\mathbb{Z}^N$ whose coordinates are all even integers, serving as an
intermediate-density witness when $N \ge 1$. -/
def evenCoordSet (N : ℕ) : Set (Fin N → ℤ) :=
  piSet N {z : ℤ | Even z}

lemma evenCoordSet_def (N : ℕ) : evenCoordSet N = piSet N {z : ℤ | Even z} := rfl

@[simp, grind =]
lemma mem_evenCoordSet_iff {N : ℕ} {x : Fin N → ℤ} :
    x ∈ evenCoordSet N ↔ ∀ i : Fin N, Even (x i) :=
  Iff.rfl

/-- For $N \ge 1$, the singleton $\{0\} \subset \mathbb{Z}^N$ has upper Banach density $0$. -/
theorem upperBanachDensityZN_singleton_zero {N : ℕ} (hN : 0 < N) :
    upperBanachDensityZN ({(0 : Fin N → ℤ)} : Set (Fin N → ℤ)) = 0 :=
  upperBanachDensityZN_eq_zero_of_finite hN (Set.finite_singleton 0)

private lemma card_filter_even_Icc_ge (n : ℕ) (c : ℤ) :
    n ≤ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ Even (t + c))).card := by
  classical
  let f : ℕ → ℤ := fun k ↦ if Even c then (2 * (k : ℤ) - (n : ℤ)) + (n % 2 : ℕ)
    else (2 * (k : ℤ) - (n : ℤ)) + ((n + 1) % 2 : ℕ)
  have hcard : (Finset.range n).card ≤
      ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ Even (t + c))).card := by
    refine Finset.card_le_card_of_injOn f ?_ fun _ _ _ _ h ↦ by
      dsimp only [f] at h; split_ifs at h <;> omega
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    dsimp only [f]
    split_ifs with hc
    · obtain ⟨m, rfl⟩ := hc
      exact ⟨⟨by omega, by omega⟩, ⟨(k : ℤ) - ((n / 2 : ℕ) : ℤ) + m, by omega⟩⟩
    · rw [Int.not_even_iff_odd] at hc
      obtain ⟨m, rfl⟩ := hc
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact ⟨(k : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) + m + 1, by omega⟩
  simpa using hcard

private lemma card_filter_even_Icc_le (n : ℕ) (c : ℤ) :
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ Even (t + c))).card ≤ n + 1 := by
  classical
  let g : ℤ → ℕ := fun t ↦ (t + (n : ℤ)).toNat / 2
  have hcard : ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ Even (t + c))).card ≤
      (Finset.range (n + 1)).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_coe, Finset.mem_range]; dsimp only [g]; omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
      dsimp only [g] at h
      obtain ⟨m₁, hm₁⟩ := ht₁.2; obtain ⟨m₂, hm₂⟩ := ht₂.2; omega
  simpa using hcard

/-- For every dimension $N$, the even-coordinate lattice $(2\mathbb{Z})^N$ has strictly positive
upper Banach density (at least $2^{-N}$). -/
theorem upperBanachDensityZN_evenCoordSet_pos (N : ℕ) :
    0 < upperBanachDensityZN (evenCoordSet N) := by
  have h1 : (1 / 2 : ℝ) ≤ upperBanachDensityZN (piSet 1 {z : ℤ | Even z}) := by
    refine le_trans ?_ (seqUpperDensity_le_upperBanachDensityZN (piSet 1 {z : ℤ | Even z}) 0)
    rw [seqUpperDensity_def]
    have hge : ∀ n : ℕ, (n : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤
        cubeDensity (piSet 1 {z : ℤ | Even z}) n 0 := fun n ↦ by
      classical
      rw [cubeDensity_def, card_cubeWindow, pow_one]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hfil : (cubeWindow 1 n).filter (fun x ↦ x + 0 ∈ piSet 1 {z : ℤ | Even z}) =
          Fintype.piFinset (fun _ : Fin 1 ↦
            (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ Even (t + 0))) := by
        ext x
        simp only [Finset.mem_filter, mem_cubeWindow_iff, mem_piSet_iff, Pi.add_apply,
          Pi.zero_apply, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
        exact forall_and.symm
      rw [hfil, Fintype.card_piFinset_const, pow_one]
      exact Nat.cast_le.mpr (card_filter_even_Icc_ge n 0)
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      have hrew : (fun n : ℕ ↦ (n : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) =
          fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
        funext n; have hpos : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [hrew]
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        (tendsto_const_div_two_mul_add_one (1 / 2 : ℝ) (by positivity))
    calc (1 / 2 : ℝ)
        = Filter.limsup (fun n : ℕ ↦ (n : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop :=
          hlim.limsup_eq.symm
      _ ≤ Filter.limsup (fun n ↦ cubeDensity (piSet 1 {z : ℤ | Even z}) n 0) Filter.atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall hge)
            hlim.isCoboundedUnder_le (isBoundedUnder_cubeDensity _ _)
  rw [evenCoordSet_def]
  exact upperBanachDensityZN_piSet_pos (by linarith)

/-- For every dimension $N \ge 1$, the even-coordinate lattice $(2\mathbb{Z})^N$ has upper Banach
density strictly less than $1$ (in fact at most $1 / 2$). -/
theorem upperBanachDensityZN_evenCoordSet_lt_one {N : ℕ} (hN : 0 < N) :
    upperBanachDensityZN (evenCoordSet N) < 1 := by
  have hle_half : upperBanachDensityZN (evenCoordSet N) ≤ 1 / 2 := by
    refine (upperBanachDensityZN_le_iff (evenCoordSet N)).mpr fun a ↦ ?_
    have hbound : ∀ n : ℕ, cubeDensity (evenCoordSet N) n (a n) ≤
        ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := fun n ↦ by
      classical
      let i₀ : Fin N := ⟨0, hN⟩
      let S₀ : Finset ℤ :=
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun t ↦ Even (t + a n i₀))
      have hsub : (cubeWindow N n).filter (fun x ↦ x + a n ∈ evenCoordSet N) ⊆
          Fintype.piFinset (fun i : Fin N ↦
            if i = i₀ then S₀ else Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        intro x hx
        rw [Finset.mem_filter, mem_cubeWindow_iff] at hx
        rw [Fintype.mem_piFinset]
        intro i
        split_ifs with hi
        · subst hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hx.1 i₀), hx.2 i₀⟩
        · exact Finset.mem_Icc.mpr (hx.1 i)
      have hcard_prod :
          (Fintype.piFinset (fun i : Fin N ↦
            if i = i₀ then S₀ else Finset.Icc (-(n : ℤ)) (n : ℤ))).card =
          S₀.card * (2 * n + 1) ^ (N - 1) := by
        rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte]
        congr 1
        have hIcc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
          rw [Int.card_Icc]; omega
        have hrest : ∀ i ∈ Finset.univ.erase i₀,
            (if i = i₀ then S₀ else Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 :=
          fun i hi ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hi), hIcc]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have hcard_le : ((cubeWindow N n).filter (fun x ↦ x + a n ∈ evenCoordSet N)).card ≤
          (n + 1) * (2 * n + 1) ^ (N - 1) :=
        (Finset.card_le_card hsub).trans <|
          hcard_prod.le.trans (Nat.mul_le_mul_right _ (card_filter_even_Icc_le n (a n i₀)))
      rw [cubeDensity_def, card_cubeWindow]
      have hpow_split : (2 * n + 1) ^ N = (2 * n + 1) * (2 * n + 1) ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
      have hpos_pow : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ (N - 1) := by positivity
      calc (((cubeWindow N n).filter (fun x ↦ x + a n ∈ evenCoordSet N)).card : ℝ) /
            (((2 * n + 1) ^ N : ℕ) : ℝ)
          ≤ (((n + 1) * (2 * n + 1) ^ (N - 1) : ℕ) : ℝ) /
              (((2 * n + 1) * (2 * n + 1) ^ (N - 1) : ℕ) : ℝ) := by
            rw [← hpow_split]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
            push_cast; exact mul_div_mul_right _ _ hpos_pow.ne'
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      have hrew : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) =
          fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
        funext n; have hpos : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [hrew]
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
        (tendsto_const_div_two_mul_add_one (1 / 2 : ℝ) (by positivity))
    rw [seqUpperDensity_def]
    calc Filter.limsup (fun n ↦ cubeDensity (evenCoordSet N) n (a n)) Filter.atTop
        ≤ Filter.limsup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
            Filter.atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound)
            (isCoboundedUnder_cubeDensity _ _) hlim.isBoundedUnder_le
      _ = 1 / 2 := hlim.limsup_eq
  linarith

/-- Positive extremal `[Nontrivial]` witness: `Set.univ` has upper Banach density $1$ on
$\mathbb{Z}^N$ whenever $N \ge 1$. -/
theorem exists_upperBanachDensityZN_eq_one {N : ℕ} (hN : 0 < N) :
    Nontrivial (Fin N → ℤ) ∧ ∃ E : Set (Fin N → ℤ), upperBanachDensityZN E = 1 := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨inferInstance, Set.univ, upperBanachDensityZN_univ⟩

/-- Zero-density `[Nontrivial]` witness: both `∅` and `{0}` have upper Banach density $0$ on
$\mathbb{Z}^N$ whenever $N \ge 1$. -/
theorem exists_upperBanachDensityZN_eq_zero {N : ℕ} (hN : 0 < N) :
    Nontrivial (Fin N → ℤ) ∧
      upperBanachDensityZN (∅ : Set (Fin N → ℤ)) = 0 ∧
      upperBanachDensityZN ({(0 : Fin N → ℤ)} : Set (Fin N → ℤ)) = 0 := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨inferInstance, upperBanachDensityZN_empty, upperBanachDensityZN_singleton_zero hN⟩

/-- Intermediate `[Nontrivial]` witness: on $\mathbb{Z}^N$ ($N \ge 1$), `evenCoordSet N` has
strictly intermediate upper Banach density $0 < d^*((2\mathbb{Z})^N) < 1$. -/
theorem exists_upperBanachDensityZN_between {N : ℕ} (hN : 0 < N) :
    Nontrivial (Fin N → ℤ) ∧
      ∃ E : Set (Fin N → ℤ), 0 < upperBanachDensityZN E ∧ upperBanachDensityZN E < 1 := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨inferInstance, evenCoordSet N, upperBanachDensityZN_evenCoordSet_pos N,
    upperBanachDensityZN_evenCoordSet_lt_one hN⟩

end SeparationWitnesses

end Dynamics
