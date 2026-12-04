module

public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.Topology.UniformSpace.LimitSpace.Distance

import Mathlib.Topology.Order.Real

/-!
# Fixed-Set and Fixed-Point Theorems in $\Lim$-Spaces

This module establishes abstract fixed-set and fixed-point theorems in Fréchet $\Lim$-spaces
equipped with sequential Cauchy structures:
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet`,
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt`, and
  `PaperLib.LimitSpace.LimSpace.existsUnique_isFixedPt` for weakly orbitally continuous mappings
  that are locally orbital contractive with respect to a Cauchy structure $\mathfrak{C}$;
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_distance` and
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt_of_distance` for two-sided Ćirić-type contractions
  in $\mathfrak{C}_d$-complete $\Lim$-spaces;
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_subsequence` and
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt_of_subsequence` for Caristi-type contractions in
  $\mathfrak{C}_\psi$-complete $\Lim$-spaces;
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_distanceSubsequence` and
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt_of_distanceSubsequence` for generalized Ćirić
  contractions in $\mathfrak{C}_{\psi, d}$-complete $\Lim$-spaces.

## Main definitions

- `PaperLib.LimitSpace.IsFixedSet`, `PaperLib.LimitSpace.IsLocallyOrbitalContractive`: nonempty
  fixed sets and local orbital contractiveness.
- `PaperLib.LimitSpace.AgreesWithLimSpace`, `PaperLib.LimitSpace.HasReindexingInvariance`,
  `PaperLib.LimitSpace.IsDistanceBounded`, `PaperLib.LimitSpace.IsContractionGauge`,
  `PaperLib.LimitSpace.IsCaristiMajorant`: order-limit agreement, reindexing invariance, distance
  boundedness, contraction gauges, and Caristi-type majorants.

## Main results

- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet`,
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt`,
  `PaperLib.LimitSpace.LimSpace.existsUnique_isFixedPt`: general fixed-set, fixed-point, and
  uniqueness theorems.
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_distance`,
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt_of_distance`: distance-function fixed-set and
  fixed-point theorems.
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_subsequence`,
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt_of_subsequence`: Caristi-type fixed-set and
  fixed-point theorems.
- `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_distanceSubsequence`,
  `PaperLib.LimitSpace.LimSpace.exists_isFixedPt_of_distanceSubsequence`: subsequence-distance
  Ćirić-type fixed-set and fixed-point theorems.

## References

- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  Cambridge, 1990, doi:10.1017/cbo9780511526152.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, Dordrecht, 2002, doi:10.1007/978-94-015-9942-9.
- S. Banach, *Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales*, Fund. Math. **3** (1922), 133–181, doi:10.4064/fm-3-1-133-181.
- J. Caristi, *Fixed point theorems for mappings satisfying inwardness conditions*, Trans. Amer.
  Math. Soc. **215** (1976), 241–251, doi:10.1090/s0002-9947-1976-0394329-4.
-/

public section

open Filter Set

namespace PaperLib.LimitSpace

/-! ### Fixed Sets and Local Orbital Contractiveness -/

section AbstractFixedPoint

variable {X : Type*}

/-- A nonempty subset $A \subseteq X$ is a *fixed set* of $f : X \to X$ if $f(A) = A$. -/
def IsFixedSet (f : X → X) (A : Set X) : Prop :=
  A.Nonempty ∧ f '' A = A

/-- Definitional unfolding of `PaperLib.LimitSpace.IsFixedSet`. -/
lemma isFixedSet_def (f : X → X) (A : Set X) :
    IsFixedSet f A = (A.Nonempty ∧ f '' A = A) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.IsFixedSet`. -/
lemma isFixedSet_iff (f : X → X) (A : Set X) :
    IsFixedSet f A ↔ A.Nonempty ∧ f '' A = A :=
  Iff.rfl

@[simp]
lemma isFixedSet_singleton_iff (f : X → X) (x : X) :
    IsFixedSet f {x} ↔ Function.IsFixedPt f x := by
  simp [IsFixedSet, Function.IsFixedPt]

/-- A mapping $f : X \to X$ is *locally orbital contractive at $x_0 \in X$* with respect to a
family $\mathfrak{C} \subseteq s(X)$ if
$O(f, x_0) \in (\mathfrak{C} \cap s^\infty(X)) \cup (s(X) \setminus s^\infty(X))$. -/
def IsLocallyOrbitalContractive (C : Set (ℕ → X)) (f : X → X) (x₀ : X) : Prop :=
  orbitSeq f x₀ ∈ (C ∩ {x : ℕ → X | Function.Injective x}) ∪
    {x : ℕ → X | Function.Injective x}ᶜ

/-- Definitional unfolding of `PaperLib.LimitSpace.IsLocallyOrbitalContractive`. -/
lemma isLocallyOrbitalContractive_def (C : Set (ℕ → X)) (f : X → X) (x₀ : X) :
    IsLocallyOrbitalContractive C f x₀ =
      (orbitSeq f x₀ ∈ (C ∩ {x : ℕ → X | Function.Injective x}) ∪
        {x : ℕ → X | Function.Injective x}ᶜ) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.IsLocallyOrbitalContractive`. -/
lemma isLocallyOrbitalContractive_iff (C : Set (ℕ → X)) (f : X → X) (x₀ : X) :
    IsLocallyOrbitalContractive C f x₀ ↔
      (orbitSeq f x₀ ∈ C ∧ Function.Injective (orbitSeq f x₀)) ∨
        ¬ Function.Injective (orbitSeq f x₀) :=
  Iff.rfl

/-- Implication characterization of `PaperLib.LimitSpace.IsLocallyOrbitalContractive`. -/
lemma isLocallyOrbitalContractive_iff_imp (C : Set (ℕ → X)) (f : X → X) (x₀ : X) :
    IsLocallyOrbitalContractive C f x₀ ↔
      (Function.Injective (orbitSeq f x₀) → orbitSeq f x₀ ∈ C) := by
  constructor
  · rintro (⟨hmem, _⟩ | hninj) hinj
    · exact hmem
    · exact False.elim (hninj hinj)
  · intro h
    by_cases hinj : Function.Injective (orbitSeq f x₀)
    · exact Or.inl ⟨h hinj, hinj⟩
    · exact Or.inr hinj

/-- Any mapping whose orbit at $x_0$ belongs to $\mathfrak{C}$ is locally orbital contractive at
$x_0$. -/
lemma isLocallyOrbitalContractive_of_mem {C : Set (ℕ → X)} {f : X → X} {x₀ : X}
    (hx₀ : orbitSeq f x₀ ∈ C) :
    IsLocallyOrbitalContractive C f x₀ := by
  by_cases hinj : Function.Injective (orbitSeq f x₀)
  · exact Or.inl ⟨hx₀, hinj⟩
  · exact Or.inr hinj

private lemma image_lim_orbitSeq_eq {L : LimSpace X} {f : X → X}
    (hcont : L.IsWeaklyOrbitalContinuous f) {x₀ : X}
    (hconv : orbitSeq f x₀ ∈ L.convergent) :
    f '' L.lim (orbitSeq f x₀) = L.lim (orbitSeq f x₀) := by
  rw [← (L.isWeaklyOrbitalContinuous_iff f).mp hcont x₀ hconv, comp_orbitSeq,
    ← L.lim_shift (orbitSeq f x₀)]

private lemma exists_iterate_lt_eq_of_not_injective {f : X → X} {x₀ : X}
    (hninj : ¬ Function.Injective (orbitSeq f x₀)) :
    ∃ k l : ℕ, k < l ∧ f^[k] x₀ = f^[l] x₀ := by
  rw [Function.Injective] at hninj
  push Not at hninj
  rcases hninj with ⟨a, b, hab_eq, hab_ne⟩
  simp only [orbitSeq_apply] at hab_eq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ⟨a, b, hab, hab_eq⟩
  · exact False.elim (hab_ne rfl)
  · exact ⟨b, a, hba, hab_eq.symm⟩

/-- **Abstract Fixed-Set Theorem**: If $(X, \Lim)$ is a $\mathfrak{C}$-complete $\Lim$-space for a
Cauchy structure $\mathfrak{C}$, and $f : X \to X$ is weakly orbital continuous and locally orbital
contractive at $x_0 \in X$, then $f$ admits a nonempty fixed set. -/
theorem LimSpace.exists_isFixedSet (L : LimSpace X) {C : Set (ℕ → X)}
    (hcomp : L.IsComplete C)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f)
    {x₀ : X} (hloc : IsLocallyOrbitalContractive C f x₀) :
    ∃ A : Set X, IsFixedSet f A := by
  rcases hloc with ⟨horb, hinj⟩ | hninj
  · have hconv : orbitSeq f x₀ ∈ L.convergent := (L.isComplete_iff C).mp hcomp _ horb hinj
    exact ⟨L.lim (orbitSeq f x₀), (L.mem_convergent_iff _).mp hconv,
      image_lim_orbitSeq_eq hcont hconv⟩
  · obtain ⟨k, l, hkl, heq⟩ := exists_iterate_lt_eq_of_not_injective hninj
    let A : Set X := {y : X | ∃ i : ℕ, k ≤ i ∧ i < l ∧ f^[i] x₀ = y}
    refine ⟨A, ⟨f^[k] x₀, k, le_rfl, hkl, rfl⟩, ?_⟩
    ext y
    simp only [Set.mem_image, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨i, hki, hil, rfl⟩, rfl⟩
      rw [← Function.iterate_succ_apply' f i x₀, Nat.succ_eq_add_one]
      by_cases hil1 : i + 1 < l
      · exact ⟨i + 1, by omega, hil1, rfl⟩
      · have hil_eq : i + 1 = l := by omega
        rw [hil_eq, ← heq]
        exact ⟨k, le_rfl, hkl, rfl⟩
    · rintro ⟨i, hki, hil, rfl⟩
      by_cases hik : i = k
      · subst hik
        refine ⟨f^[l - 1] x₀, ⟨l - 1, by omega, by omega, rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' f (l - 1) x₀, Nat.succ_eq_add_one,
          show l - 1 + 1 = l by omega, heq]
      · refine ⟨f^[i - 1] x₀, ⟨i - 1, by omega, by omega, rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' f (i - 1) x₀, Nat.succ_eq_add_one,
          show i - 1 + 1 = i by omega]

/-- **Abstract Fixed-Point Theorem**: If $\mathfrak{C}$ is a strong Cauchy structure, $(X, \Lim)$
is $\mathfrak{C}$-complete and $\mathfrak{C}$-Fréchet, $f : X \to X$ is weakly orbital
continuous, and $O(f, x_0) \in \mathfrak{C}$, then $f$ admits a fixed point. -/
theorem LimSpace.exists_isFixedPt (L : LimSpace X) {C : Set (ℕ → X)}
    (hS : IsStrongCauchyStructure C) (hcomp : L.IsComplete C) (hF : L.IsFrechet C)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f)
    {x₀ : X} (horb : orbitSeq f x₀ ∈ C) :
    ∃ x : X, Function.IsFixedPt f x := by
  by_cases hinj : Function.Injective (orbitSeq f x₀)
  · have hconv : orbitSeq f x₀ ∈ L.convergent := (L.isComplete_iff C).mp hcomp _ horb hinj
    rcases (L.isFrechet_iff C).mp hF (orbitSeq f x₀) hconv horb with ⟨x, hlim⟩
    have himg := image_lim_orbitSeq_eq hcont hconv
    rw [hlim, Set.image_singleton, Set.singleton_eq_singleton_iff] at himg
    exact ⟨x, himg⟩
  · obtain ⟨k, l, hkl, heq⟩ := exists_iterate_lt_eq_of_not_injective hinj
    let m : ℕ := l - k - 1
    have hm_eq : k + (m + 1) = l := by omega
    let z : Fin (m + 1) → X := fun i ↦ f^[k + i.1] x₀
    have hper : periodicSeq z = fun n ↦ orbitSeq f x₀ (n + k) := by
      rw [← orbitSeqFrom_periodic_of_iterate_eq hkl heq]
      ext n
      simp [Nat.add_comm]
    have hperC : periodicSeq z ∈ C := by
      rw [hper]
      exact hS.isCauchyStructure.shift_add horb k
    have hz_eq := hS.periodicSeq_eq z hperC
    simp only [z, Fin.val_zero, Nat.add_zero] at hz_eq
    refine ⟨f^[k + m] x₀, ?_⟩
    change f (f^[k + m] x₀) = f^[k + m] x₀
    rw [← Function.iterate_succ_apply' f (k + m) x₀, Nat.succ_eq_add_one,
      show k + m + 1 = l by omega, ← heq, hz_eq]

/-- **Abstract Unique Fixed-Point Theorem**: If in addition to the hypotheses of
`PaperLib.LimitSpace.LimSpace.exists_isFixedPt`, $\{f^n(x)\} \alt \{f^n(y)\} \in \mathfrak{C}$
for all $x, y \in X$, then $f$ has a unique fixed point. -/
theorem LimSpace.existsUnique_isFixedPt (L : LimSpace X) {C : Set (ℕ → X)}
    (hS : IsStrongCauchyStructure C) (hcomp : L.IsComplete C) (hF : L.IsFrechet C)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f)
    {x₀ : X} (horb : orbitSeq f x₀ ∈ C)
    (halt : ∀ x y : X, altSeq (orbitSeq f x) (orbitSeq f y) ∈ C) :
    ∃! x : X, Function.IsFixedPt f x := by
  obtain ⟨x, hx⟩ := L.exists_isFixedPt hS hcomp hF hcont horb
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hxy : altSeq (constSeq x) (constSeq y) ∈ C := by
    rw [← orbitSeq_of_isFixedPt hx, ← orbitSeq_of_isFixedPt hy]
    exact halt x y
  exact (hS.eq_of_altSeq_constSeq hxy).symm

end AbstractFixedPoint

/-! ### Fixed-Set and Fixed-Point Theorems in $\mathfrak{C}_d$-Complete $\Lim$-Spaces -/

section DistanceFixedPoint

variable {X Y : Type*}

/-- Squeeze agreement between a partial order on $Y$ and a $\Lim$-space structure $(Y, \Lim_Y)$:
if $\{\alpha_n\}, \{\beta_n\} \in c(Y)$ satisfy $\Lim_Y\{\alpha_n\} = \Lim_Y\{\beta_n\}$ and
$\alpha_n \le \gamma_n \le \beta_n$ for all $n$, then $\{\gamma_n\} \in c(Y)$ and
$\Lim_Y\{\gamma_n\} = \Lim_Y\{\alpha_n\}$. -/
def AgreesWithLimSpace [Preorder Y] (L_Y : LimSpace Y) : Prop :=
  ∀ α β γ : ℕ → Y,
    α ∈ L_Y.convergent →
    β ∈ L_Y.convergent →
    L_Y.lim α = L_Y.lim β →
    (∀ n : ℕ, α n ≤ γ n ∧ γ n ≤ β n) →
    γ ∈ L_Y.convergent ∧ L_Y.lim γ = L_Y.lim α

/-- Definitional unfolding of `PaperLib.LimitSpace.AgreesWithLimSpace`. -/
lemma agreesWithLimSpace_def [Preorder Y] (L_Y : LimSpace Y) :
    AgreesWithLimSpace L_Y =
      (∀ α β γ : ℕ → Y,
        α ∈ L_Y.convergent →
        β ∈ L_Y.convergent →
        L_Y.lim α = L_Y.lim β →
        (∀ n : ℕ, α n ≤ γ n ∧ γ n ≤ β n) →
        γ ∈ L_Y.convergent ∧ L_Y.lim γ = L_Y.lim α) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.AgreesWithLimSpace`. -/
lemma agreesWithLimSpace_iff [Preorder Y] (L_Y : LimSpace Y) :
    AgreesWithLimSpace L_Y ↔
      ∀ α β γ : ℕ → Y,
        α ∈ L_Y.convergent →
        β ∈ L_Y.convergent →
        L_Y.lim α = L_Y.lim β →
        (∀ n : ℕ, α n ≤ γ n ∧ γ n ≤ β n) →
        γ ∈ L_Y.convergent ∧ L_Y.lim γ = L_Y.lim α :=
  Iff.rfl

/-- Ordinary sequential convergence on `ℝ` satisfies `PaperLib.LimitSpace.AgreesWithLimSpace`. -/
lemma agreesWithLimSpace_ofTendsto_real :
    AgreesWithLimSpace (LimSpace.ofTendsto ℝ) := by
  intro α β γ hα hβ hlim hle
  rw [LimSpace.mem_convergent_iff] at hα hβ
  rcases hα with ⟨a, ha⟩
  rcases hβ with ⟨b, hb⟩
  have ha' : Filter.Tendsto α Filter.atTop (nhds a) :=
    (LimSpace.mem_ofTendsto_lim_iff α a).mp ha
  have hb' : Filter.Tendsto β Filter.atTop (nhds b) :=
    (LimSpace.mem_ofTendsto_lim_iff β b).mp hb
  have hab : a = b := by
    have ha_mem : a ∈ (LimSpace.ofTendsto ℝ).lim β := by
      rw [← hlim]
      exact ha
    exact tendsto_nhds_unique ((LimSpace.mem_ofTendsto_lim_iff β a).mp ha_mem) hb'
  subst hab
  have hγ : Filter.Tendsto γ Filter.atTop (nhds a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha' hb'
      (fun n ↦ (hle n).1) (fun n ↦ (hle n).2)
  refine ⟨(LimSpace.mem_convergent_iff _ _).mpr ⟨a, (LimSpace.mem_ofTendsto_lim_iff γ a).mpr hγ⟩,
    ?_⟩
  ext y
  simp only [LimSpace.mem_ofTendsto_lim_iff]
  constructor
  · intro hy
    have hya : y = a := tendsto_nhds_unique hy hγ
    rw [hya]
    exact ha'
  · intro hy
    have hya : y = a := tendsto_nhds_unique hy ha'
    rw [hya]
    exact hγ

/-- Invariance of $\Lim_Y$-limits under reindexing by sequences $p : \mathbb{N} \to \mathbb{N}$
with $p_k \to \infty$. -/
def HasReindexingInvariance (L_Y : LimSpace Y) : Prop :=
  ∀ (u : ℕ → Y) (p : ℕ → ℕ),
    u ∈ L_Y.convergent →
    Filter.Tendsto p Filter.atTop Filter.atTop →
    (u ∘ p) ∈ L_Y.convergent ∧ L_Y.lim (u ∘ p) = L_Y.lim u

/-- Definitional unfolding of `PaperLib.LimitSpace.HasReindexingInvariance`. -/
lemma hasReindexingInvariance_def (L_Y : LimSpace Y) :
    HasReindexingInvariance L_Y =
      (∀ (u : ℕ → Y) (p : ℕ → ℕ),
        u ∈ L_Y.convergent →
        Filter.Tendsto p Filter.atTop Filter.atTop →
        (u ∘ p) ∈ L_Y.convergent ∧ L_Y.lim (u ∘ p) = L_Y.lim u) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.HasReindexingInvariance`. -/
lemma hasReindexingInvariance_iff (L_Y : LimSpace Y) :
    HasReindexingInvariance L_Y ↔
      ∀ (u : ℕ → Y) (p : ℕ → ℕ),
        u ∈ L_Y.convergent →
        Filter.Tendsto p Filter.atTop Filter.atTop →
        (u ∘ p) ∈ L_Y.convergent ∧ L_Y.lim (u ∘ p) = L_Y.lim u :=
  Iff.rfl

/-- Ordinary sequential convergence on any `T2Space` satisfies
`PaperLib.LimitSpace.HasReindexingInvariance`. -/
lemma hasReindexingInvariance_ofTendsto (Y : Type*) [TopologicalSpace Y] [T2Space Y] :
    HasReindexingInvariance (LimSpace.ofTendsto Y) := by
  intro u p hu hp
  rw [LimSpace.mem_convergent_iff] at hu
  rcases hu with ⟨a, ha⟩
  have ha' : Filter.Tendsto u Filter.atTop (nhds a) :=
    (LimSpace.mem_ofTendsto_lim_iff u a).mp ha
  have hcomp : Filter.Tendsto (u ∘ p) Filter.atTop (nhds a) := ha'.comp hp
  refine ⟨(LimSpace.mem_convergent_iff _ _).mpr
    ⟨a, (LimSpace.mem_ofTendsto_lim_iff (u ∘ p) a).mpr hcomp⟩, ?_⟩
  ext y
  simp only [LimSpace.mem_ofTendsto_lim_iff]
  constructor
  · intro hy
    have hya : y = a := tendsto_nhds_unique hy hcomp
    rw [hya]
    exact ha'
  · intro hy
    have hya : y = a := tendsto_nhds_unique hy ha'
    rw [hya]
    exact hcomp

/-- Order-boundedness of a subset $A \subseteq X$ with respect to $d : X \times X \to Y$. -/
def IsDistanceBounded [Preorder Y] (d : X → X → Y) (A : Set X) : Prop :=
  ∃ α β : Y, ∀ x ∈ A, ∀ y ∈ A, α ≤ d x y ∧ d x y ≤ β

/-- Definitional unfolding of `PaperLib.LimitSpace.IsDistanceBounded`. -/
lemma isDistanceBounded_def [Preorder Y] (d : X → X → Y) (A : Set X) :
    IsDistanceBounded d A = (∃ α β : Y, ∀ x ∈ A, ∀ y ∈ A, α ≤ d x y ∧ d x y ≤ β) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.IsDistanceBounded`. -/
lemma isDistanceBounded_iff [Preorder Y] (d : X → X → Y) (A : Set X) :
    IsDistanceBounded d A ↔ ∃ α β : Y, ∀ x ∈ A, ∀ y ∈ A, α ≤ d x y ∧ d x y ≤ β :=
  Iff.rfl

/-- A mapping $\lambda : Y \to Y$ belongs to $\Lambda(Y)$ with limit set $S \subseteq Y$ if
$\lambda$ is monotone, $S$ is nonempty, and $\Lim_Y\{\lambda^n(\alpha)\} = S$ for every
$\alpha \in Y$. -/
def IsContractionGauge [Preorder Y] (L_Y : LimSpace Y) (lam : Y → Y) (S : Set Y) : Prop :=
  Monotone lam ∧ S.Nonempty ∧ ∀ α : Y, L_Y.lim (fun n ↦ lam^[n] α) = S

/-- Definitional unfolding of `PaperLib.LimitSpace.IsContractionGauge`. -/
lemma isContractionGauge_def [Preorder Y] (L_Y : LimSpace Y) (lam : Y → Y) (S : Set Y) :
    IsContractionGauge L_Y lam S =
      (Monotone lam ∧ S.Nonempty ∧ ∀ α : Y, L_Y.lim (fun n ↦ lam^[n] α) = S) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.IsContractionGauge`. -/
lemma isContractionGauge_iff [Preorder Y] (L_Y : LimSpace Y) (lam : Y → Y) (S : Set Y) :
    IsContractionGauge L_Y lam S ↔
      Monotone lam ∧ S.Nonempty ∧ ∀ α : Y, L_Y.lim (fun n ↦ lam^[n] α) = S :=
  Iff.rfl

private lemma orbit_distance_bounds [Preorder Y] {d : X → X → Y} {f : X → X} {x₀ : X}
    {α β : Y} (hbdd : ∀ x ∈ orbitSet f x₀, ∀ y ∈ orbitSet f x₀, α ≤ d x y ∧ d x y ≤ β)
    {lam₁ lam₂ : Y → Y} (hlam₁ : Monotone lam₁) (hlam₂ : Monotone lam₂)
    (hcontr : ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
        ∃ x'' ∈ orbitSetFrom f x₀ (n - 1), ∃ y'' ∈ orbitSetFrom f x₀ (n - 1),
          lam₁ (d x' y') ≤ d x y ∧ d x y ≤ lam₂ (d x'' y'')) :
    ∀ n : ℕ, ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
      lam₁^[n] α ≤ d x y ∧ d x y ≤ lam₂^[n] β := by
  intro n
  induction n with
  | zero =>
    intro x hx y hy
    rw [orbitSetFrom_zero] at hx hy
    simpa using hbdd x hx y hy
  | succ n ih =>
    intro x hx y hy
    obtain ⟨x', hx', y', hy', x'', hx'', y'', hy'', hlo, hhi⟩ :=
      hcontr (n + 1) (Nat.le_add_left 1 n) x hx y hy
    simp only [Nat.add_sub_cancel] at hx' hy' hx'' hy''
    have h1 := (ih x' hx' y' hy').1
    have h2 := (ih x'' hx'' y'' hy'').2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(hlam₁ h1).trans hlo, hhi.trans (hlam₂ h2)⟩

private lemma tendsto_min_of_tendsto {m n : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ min (m k) (n k)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop] at hm hn ⊢
  intro b
  rcases hm b with ⟨N₁, hN₁⟩
  rcases hn b with ⟨N₂, hN₂⟩
  exact ⟨max N₁ N₂, fun k hk ↦ le_min (hN₁ k (le_trans (le_max_left N₁ N₂) hk))
    (hN₂ k (le_trans (le_max_right N₁ N₂) hk))⟩

/-- Under two-sided Ćirić-type contraction bounds, the Picard orbit $O(f, x_0)$ belongs to
$\mathfrak{C}_d$. -/
lemma orbitSeq_mem_distanceCauchyStructure [Preorder Y] (L_Y : LimSpace Y)
    (hagree : AgreesWithLimSpace L_Y) (hreidx : HasReindexingInvariance L_Y)
    (d : X → X → Y) (f : X → X) (x₀ : X)
    (hbdd : IsDistanceBounded d (orbitSet f x₀))
    (lam₁ lam₂ : Y → Y) (S : Set Y)
    (hlam₁ : IsContractionGauge L_Y lam₁ S) (hlam₂ : IsContractionGauge L_Y lam₂ S)
    (hcontr : ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
        ∃ x'' ∈ orbitSetFrom f x₀ (n - 1), ∃ y'' ∈ orbitSetFrom f x₀ (n - 1),
          lam₁ (d x' y') ≤ d x y ∧ d x y ≤ lam₂ (d x'' y'')) :
    orbitSeq f x₀ ∈ distanceCauchyStructure L_Y d := by
  rcases hbdd with ⟨α, β, hbdd⟩
  have hbounds := orbit_distance_bounds hbdd hlam₁.1 hlam₂.1 hcontr
  have hconv₁ : (fun n ↦ lam₁^[n] α) ∈ L_Y.convergent := by
    rw [LimSpace.mem_convergent_iff, hlam₁.2.2 α]
    exact hlam₁.2.1
  have hconv₂ : (fun n ↦ lam₂^[n] β) ∈ L_Y.convergent := by
    rw [LimSpace.mem_convergent_iff, hlam₂.2.2 β]
    exact hlam₂.2.1
  have hpair : ∀ m n : ℕ → ℕ,
      Filter.Tendsto m Filter.atTop Filter.atTop →
      Filter.Tendsto n Filter.atTop Filter.atTop →
      (fun k ↦ d (orbitSeq f x₀ (m k)) (orbitSeq f x₀ (n k))) ∈ L_Y.convergent ∧
        L_Y.lim (fun k ↦ d (orbitSeq f x₀ (m k)) (orbitSeq f x₀ (n k))) = S := by
    intro m n hm hn
    let p : ℕ → ℕ := fun k ↦ min (m k) (n k)
    have hp : Filter.Tendsto p Filter.atTop Filter.atTop := tendsto_min_of_tendsto hm hn
    obtain ⟨h1c, h1l⟩ := hreidx (fun k ↦ lam₁^[k] α) p hconv₁ hp
    obtain ⟨h2c, h2l⟩ := hreidx (fun k ↦ lam₂^[k] β) p hconv₂ hp
    have hlim_eq : L_Y.lim ((fun k ↦ lam₁^[k] α) ∘ p) = L_Y.lim ((fun k ↦ lam₂^[k] β) ∘ p) := by
      rw [h1l, h2l, hlam₁.2.2 α, hlam₂.2.2 β]
    have hsqueeze : ∀ k : ℕ,
        ((fun j ↦ lam₁^[j] α) ∘ p) k ≤ d (orbitSeq f x₀ (m k)) (orbitSeq f x₀ (n k)) ∧
        d (orbitSeq f x₀ (m k)) (orbitSeq f x₀ (n k)) ≤ ((fun j ↦ lam₂^[j] β) ∘ p) k := by
      intro k
      have hmk : orbitSeq f x₀ (m k) ∈ orbitSetFrom f x₀ (p k) := by
        rw [mem_orbitSetFrom_iff]
        refine ⟨m k - p k, ?_⟩
        simp only [orbitSeq_apply]
        dsimp only [p]
        rw [show min (m k) (n k) + (m k - min (m k) (n k)) = m k by omega]
      have hnk : orbitSeq f x₀ (n k) ∈ orbitSetFrom f x₀ (p k) := by
        rw [mem_orbitSetFrom_iff]
        refine ⟨n k - p k, ?_⟩
        simp only [orbitSeq_apply]
        dsimp only [p]
        rw [show min (m k) (n k) + (n k - min (m k) (n k)) = n k by omega]
      exact hbounds (p k) (orbitSeq f x₀ (m k)) hmk (orbitSeq f x₀ (n k)) hnk
    obtain ⟨hgc, hgl⟩ := hagree _ _ _ h1c h2c hlim_eq hsqueeze
    refine ⟨hgc, ?_⟩
    rw [hgl, h1l, hlam₁.2.2 α]
  rw [mem_distanceCauchyStructure_iff]
  intro m n hm hn
  refine ⟨(hpair m n hm hn).1, fun m' n' hm' hn' ↦ ?_⟩
  rw [(hpair m n hm hn).2, (hpair m' n' hm' hn').2]

/-- **Distance-Function Fixed-Set Theorem**: Under two-sided Ćirić-type contraction bounds in a
$\mathfrak{C}_d$-complete $\Lim$-space (with squeeze agreement and $\mathfrak{N}$-reindexing
invariance on $Y$), every weakly orbitally continuous map $f$ with bounded orbit admits a nonempty
fixed set. -/
theorem LimSpace.exists_isFixedSet_of_distance [Preorder Y] (L : LimSpace X) (L_Y : LimSpace Y)
    (hagree : AgreesWithLimSpace L_Y) (hreidx : HasReindexingInvariance L_Y)
    (d : X → X → Y) (hcomp : L.IsComplete (distanceCauchyStructure L_Y d))
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f) {x₀ : X}
    (hbdd : IsDistanceBounded d (orbitSet f x₀))
    (lam₁ lam₂ : Y → Y) (S : Set Y)
    (hlam₁ : IsContractionGauge L_Y lam₁ S) (hlam₂ : IsContractionGauge L_Y lam₂ S)
    (hcontr : ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
        ∃ x'' ∈ orbitSetFrom f x₀ (n - 1), ∃ y'' ∈ orbitSetFrom f x₀ (n - 1),
          lam₁ (d x' y') ≤ d x y ∧ d x y ≤ lam₂ (d x'' y'')) :
    ∃ A : Set X, IsFixedSet f A := by
  have horb := orbitSeq_mem_distanceCauchyStructure L_Y hagree hreidx d f x₀ hbdd lam₁ lam₂ S
    hlam₁ hlam₂ hcontr
  exact L.exists_isFixedSet hcomp hcont (isLocallyOrbitalContractive_of_mem horb)

/-- **Distance-Function Fixed-Point Theorem**: Under the hypotheses of
`PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_distance`, if additionally $\mathfrak{C}_d$ is
a strong Cauchy structure (e.g. when $d$ is a $Y$-valued distance and $\Lim_Y\langle \alpha \rangle$
is injective) and $(X, \Lim)$ is $\mathfrak{C}_d$-Fréchet, then $f$ admits a fixed point. -/
theorem LimSpace.exists_isFixedPt_of_distance [Preorder Y] (L : LimSpace X) (L_Y : LimSpace Y)
    (hagree : AgreesWithLimSpace L_Y) (hreidx : HasReindexingInvariance L_Y)
    (d : X → X → Y) (hS : IsStrongCauchyStructure (distanceCauchyStructure L_Y d))
    (hcomp : L.IsComplete (distanceCauchyStructure L_Y d))
    (hF : L.IsFrechet (distanceCauchyStructure L_Y d))
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f) {x₀ : X}
    (hbdd : IsDistanceBounded d (orbitSet f x₀))
    (lam₁ lam₂ : Y → Y) (S : Set Y)
    (hlam₁ : IsContractionGauge L_Y lam₁ S) (hlam₂ : IsContractionGauge L_Y lam₂ S)
    (hcontr : ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
        ∃ x'' ∈ orbitSetFrom f x₀ (n - 1), ∃ y'' ∈ orbitSetFrom f x₀ (n - 1),
          lam₁ (d x' y') ≤ d x y ∧ d x y ≤ lam₂ (d x'' y'')) :
    ∃ x : X, Function.IsFixedPt f x := by
  have horb := orbitSeq_mem_distanceCauchyStructure L_Y hagree hreidx d f x₀ hbdd lam₁ lam₂ S
    hlam₁ hlam₂ hcontr
  exact L.exists_isFixedPt hS hcomp hF hcont horb

end DistanceFixedPoint

/-! ### Caristi-Type and Ćirić-Type Theorems in $\mathfrak{C}_\psi$- and
$\mathfrak{C}_{\psi, d}$-Complete $\Lim$-Spaces -/

section CaristiAndSubsequenceFixedPoint

variable {X Y : Type*}

/-- Structural hypotheses on a majorant $\overline{\psi} : (\bigcup_{n \ge 1} X^n) \times Y \to Y$
for Caristi-type fixed-set theorems relative to $\psi$. -/
def IsCaristiMajorant [Preorder Y]
    (ψ : {l : List X // l ≠ []} → Y)
    (ψBar : {l : List X // l ≠ []} → Y → Y) : Prop :=
  (∀ (l : {l : List X // l ≠ []}) (y : Y), ψ l ≤ ψBar l y) ∧
    (∀ (l : {l : List X // l ≠ []}) (x : X) (y : Y),
      ψBar (snocList l x) y ≤ ψBar l (ψBar (singletonList x) y)) ∧
    (∀ (l : {l : List X // l ≠ []}) (y z : Y), y ≤ z → ψBar l y ≤ ψBar l z)

/-- Definitional unfolding of `PaperLib.LimitSpace.IsCaristiMajorant`. -/
lemma isCaristiMajorant_def [Preorder Y]
    (ψ : {l : List X // l ≠ []} → Y)
    (ψBar : {l : List X // l ≠ []} → Y → Y) :
    IsCaristiMajorant ψ ψBar =
      ((∀ (l : {l : List X // l ≠ []}) (y : Y), ψ l ≤ ψBar l y) ∧
        (∀ (l : {l : List X // l ≠ []}) (x : X) (y : Y),
          ψBar (snocList l x) y ≤ ψBar l (ψBar (singletonList x) y)) ∧
        (∀ (l : {l : List X // l ≠ []}) (y z : Y), y ≤ z → ψBar l y ≤ ψBar l z)) := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.IsCaristiMajorant`. -/
lemma isCaristiMajorant_iff [Preorder Y]
    (ψ : {l : List X // l ≠ []} → Y)
    (ψBar : {l : List X // l ≠ []} → Y → Y) :
    IsCaristiMajorant ψ ψBar ↔
      (∀ (l : {l : List X // l ≠ []}) (y : Y), ψ l ≤ ψBar l y) ∧
        (∀ (l : {l : List X // l ≠ []}) (x : X) (y : Y),
          ψBar (snocList l x) y ≤ ψBar l (ψBar (singletonList x) y)) ∧
        (∀ (l : {l : List X // l ≠ []}) (y z : Y), y ≤ z → ψBar l y ≤ ψBar l z) :=
  Iff.rfl

/-- Under a Caristi contraction condition along $O(f, x_0)$, the Picard orbit belongs to
$\mathfrak{C}_\psi$. -/
lemma orbitSeq_mem_subsequenceCauchyStructure [Preorder Y]
    (ψ : {l : List X // l ≠ []} → Y)
    (ψBar : {l : List X // l ≠ []} → Y → Y)
    (hmaj : IsCaristiMajorant ψ ψBar)
    (f : X → X) (φ : X → Y) (x₀ : X)
    (hcar : ∀ x ∈ orbitSet f x₀, ψBar (singletonList x) (φ (f x)) ≤ φ x) :
    orbitSeq f x₀ ∈ subsequenceCauchyStructure ψ := by
  have hind : ∀ n : ℕ,
      ψBar (prefixList (orbitSeq f x₀) n) (φ (orbitSeq f x₀ (n + 1))) ≤ φ x₀ := by
    intro n
    induction n with
    | zero =>
      simpa using hcar x₀ (self_mem_orbitSet f x₀)
    | succ n ih =>
      rw [prefixList_succ]
      have hstep1 := hmaj.2.1 (prefixList (orbitSeq f x₀) n) (orbitSeq f x₀ (n + 1))
        (φ (orbitSeq f x₀ (n + 2)))
      have hmem : orbitSeq f x₀ (n + 1) ∈ orbitSet f x₀ :=
        (mem_orbitSet_iff f x₀ _).mpr ⟨n + 1, (orbitSeq_apply f x₀ (n + 1)).symm⟩
      have hcar_n := hcar (orbitSeq f x₀ (n + 1)) hmem
      rw [← orbitSeq_succ f x₀ (n + 1)] at hcar_n
      have hstep2 := hmaj.2.2 (prefixList (orbitSeq f x₀) n) _ _ hcar_n
      exact hstep1.trans (hstep2.trans ih)
  rw [mem_subsequenceCauchyStructure_iff]
  refine ⟨φ x₀, fun n ↦ ?_⟩
  exact (hmaj.1 (prefixList (orbitSeq f x₀) n) (φ (orbitSeq f x₀ (n + 1)))).trans (hind n)

/-- **Caristi-Type Fixed-Set Theorem**: In a $\mathfrak{C}_\psi$-complete $\Lim$-space, any
weakly orbitally continuous map satisfying a Caristi-type majorant inequality along $O(f, x_0)$
admits a nonempty fixed set. -/
theorem LimSpace.exists_isFixedSet_of_subsequence [Preorder Y] (L : LimSpace X)
    (ψ : {l : List X // l ≠ []} → Y)
    (hcomp : L.IsComplete (subsequenceCauchyStructure ψ))
    (ψBar : {l : List X // l ≠ []} → Y → Y) (hmaj : IsCaristiMajorant ψ ψBar)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f)
    (φ : X → Y) {x₀ : X}
    (hcar : ∀ x ∈ orbitSet f x₀, ψBar (singletonList x) (φ (f x)) ≤ φ x) :
    ∃ A : Set X, IsFixedSet f A := by
  have horb := orbitSeq_mem_subsequenceCauchyStructure ψ ψBar hmaj f φ x₀ hcar
  exact L.exists_isFixedSet hcomp hcont (isLocallyOrbitalContractive_of_mem horb)

/-- **Caristi-Type Fixed-Point Theorem**: Under the hypotheses of
`PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_subsequence`, if additionally
$\mathfrak{C}_\psi$ is a strong Cauchy structure and $(X, \Lim)$ is $\mathfrak{C}_\psi$-Fréchet,
then $f$ admits a fixed point. -/
theorem LimSpace.exists_isFixedPt_of_subsequence [Preorder Y] (L : LimSpace X)
    (ψ : {l : List X // l ≠ []} → Y)
    (hS : IsStrongCauchyStructure (subsequenceCauchyStructure ψ))
    (hcomp : L.IsComplete (subsequenceCauchyStructure ψ))
    (hF : L.IsFrechet (subsequenceCauchyStructure ψ))
    (ψBar : {l : List X // l ≠ []} → Y → Y) (hmaj : IsCaristiMajorant ψ ψBar)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f)
    (φ : X → Y) {x₀ : X}
    (hcar : ∀ x ∈ orbitSet f x₀, ψBar (singletonList x) (φ (f x)) ≤ φ x) :
    ∃ x : X, Function.IsFixedPt f x := by
  have horb := orbitSeq_mem_subsequenceCauchyStructure ψ ψBar hmaj f φ x₀ hcar
  exact L.exists_isFixedPt hS hcomp hF hcont horb

/-- Under the generalized Ćirić contraction condition for $n > 1$ and bounded orbit distances, the
shifted Picard orbit $O(f, f(x_0))$ belongs to $\mathfrak{C}_{\psi, d}$. -/
lemma orbitSeq_succ_mem_distanceSubsequenceCauchyStructure [Preorder Y]
    (ψ : {l : List Y // l ≠ []} → Y) (hmono : IsCoordMonotone ψ)
    (d : X → X → Y) (lam : Y → Y) (hlam : Monotone lam)
    (hbdd_lam : ∀ y : Y, ∃ β : Y, ∀ n : ℕ, ψ (prefixList (fun k ↦ lam^[k] y) n) ≤ β)
    (f : X → X) (x₀ : X)
    (hcontr : ∀ n : ℕ, 1 < n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
          d x y ≤ lam (d x' y'))
    {α : Y} (hα : ∀ x ∈ orbitSet f x₀, ∀ y ∈ orbitSet f x₀, d x y ≤ α) :
    orbitSeq f (f x₀) ∈ distanceSubsequenceCauchyStructure ψ d := by
  have hbound : ∀ m : ℕ, ∀ u ∈ orbitSetFrom f x₀ (m + 1), ∀ v ∈ orbitSetFrom f x₀ (m + 1),
      d u v ≤ lam^[m] α := by
    intro m
    induction m with
    | zero =>
      intro u hu v hv
      exact hα u (orbitSetFrom_subset_orbitSet f x₀ 1 hu)
        v (orbitSetFrom_subset_orbitSet f x₀ 1 hv)
    | succ m ihm =>
      intro u hu v hv
      obtain ⟨u', hu', v', hv', huv⟩ := hcontr (m + 2) (by omega) u hu v hv
      rw [Function.iterate_succ_apply']
      exact huv.trans (hlam (ihm u' hu' v' hv'))
  have hstep : ∀ k : ℕ,
      stepDist d (orbitSeq f (f x₀)) k ≤ lam^[k] α := by
    intro k
    have hx_mem : orbitSeq f (f x₀) k ∈ orbitSetFrom f x₀ (k + 1) := by
      rw [mem_orbitSetFrom_iff]
      refine ⟨0, ?_⟩
      simp only [orbitSeq_apply, Nat.add_zero]
      exact (Function.iterate_succ_apply f k x₀).symm
    have hy_mem : orbitSeq f (f x₀) (k + 1) ∈ orbitSetFrom f x₀ (k + 1) := by
      rw [mem_orbitSetFrom_iff]
      refine ⟨1, ?_⟩
      simp only [orbitSeq_apply]
      exact (Function.iterate_succ_apply f (k + 1) x₀).symm
    rw [stepDist_apply]
    exact hbound k _ hx_mem _ hy_mem
  rcases hbdd_lam α with ⟨β, hβ⟩
  rw [mem_distanceSubsequenceCauchyStructure_iff]
  rw [isCoordMonotone_def] at hmono
  refine ⟨β, fun n ↦ ?_⟩
  exact (hmono _ _ (forall₂_prefixList hstep n)).trans (hβ n)

/-- **Generalized Ćirić Fixed-Set Theorem in $\mathfrak{C}_{\psi, d}$-Complete Spaces**: Under
coordinatewise-monotone $\psi$, bounded $\psi$-orbit sums for $\lambda$, and the generalized Ćirić
inequality for $n > 1$, every weakly orbitally continuous map $f$ with $d$-bounded orbit admits a
nonempty fixed set. -/
theorem LimSpace.exists_isFixedSet_of_distanceSubsequence [Preorder Y] (L : LimSpace X)
    (ψ : {l : List Y // l ≠ []} → Y) (hmono : IsCoordMonotone ψ)
    (d : X → X → Y) (hcomp : L.IsComplete (distanceSubsequenceCauchyStructure ψ d))
    (lam : Y → Y) (hlam : Monotone lam)
    (hbdd_lam : ∀ y : Y, ∃ β : Y, ∀ n : ℕ, ψ (prefixList (fun k ↦ lam^[k] y) n) ≤ β)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f) {x₀ : X}
    (hcontr : ∀ n : ℕ, 1 < n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
          d x y ≤ lam (d x' y'))
    (hbdd_orb : ∃ α : Y, ∀ x ∈ orbitSet f x₀, ∀ y ∈ orbitSet f x₀, d x y ≤ α) :
    ∃ A : Set X, IsFixedSet f A := by
  rcases hbdd_orb with ⟨α, hα⟩
  have horb := orbitSeq_succ_mem_distanceSubsequenceCauchyStructure ψ hmono d lam hlam hbdd_lam
    f x₀ hcontr hα
  exact L.exists_isFixedSet hcomp hcont (isLocallyOrbitalContractive_of_mem horb)

/-- **Generalized Ćirić Fixed-Point Theorem in $\mathfrak{C}_{\psi, d}$-Complete Spaces**: Under
the hypotheses of `PaperLib.LimitSpace.LimSpace.exists_isFixedSet_of_distanceSubsequence`, if
additionally $\mathfrak{C}_{\psi, d}$ is a strong Cauchy structure and $(X, \Lim)$ is
$\mathfrak{C}_{\psi, d}$-Fréchet, then $f$ admits a fixed point. -/
theorem LimSpace.exists_isFixedPt_of_distanceSubsequence [Preorder Y] (L : LimSpace X)
    (ψ : {l : List Y // l ≠ []} → Y) (hmono : IsCoordMonotone ψ)
    (d : X → X → Y)
    (hS : IsStrongCauchyStructure (distanceSubsequenceCauchyStructure ψ d))
    (hcomp : L.IsComplete (distanceSubsequenceCauchyStructure ψ d))
    (hF : L.IsFrechet (distanceSubsequenceCauchyStructure ψ d))
    (lam : Y → Y) (hlam : Monotone lam)
    (hbdd_lam : ∀ y : Y, ∃ β : Y, ∀ n : ℕ, ψ (prefixList (fun k ↦ lam^[k] y) n) ≤ β)
    {f : X → X} (hcont : L.IsWeaklyOrbitalContinuous f) {x₀ : X}
    (hcontr : ∀ n : ℕ, 1 < n →
      ∀ x ∈ orbitSetFrom f x₀ n, ∀ y ∈ orbitSetFrom f x₀ n,
        ∃ x' ∈ orbitSetFrom f x₀ (n - 1), ∃ y' ∈ orbitSetFrom f x₀ (n - 1),
          d x y ≤ lam (d x' y'))
    (hbdd_orb : ∃ α : Y, ∀ x ∈ orbitSet f x₀, ∀ y ∈ orbitSet f x₀, d x y ≤ α) :
    ∃ x : X, Function.IsFixedPt f x := by
  rcases hbdd_orb with ⟨α, hα⟩
  have horb := orbitSeq_succ_mem_distanceSubsequenceCauchyStructure ψ hmono d lam hlam hbdd_lam
    f x₀ hcontr hα
  exact L.exists_isFixedPt hS hcomp hF hcont horb

end CaristiAndSubsequenceFixedPoint

end PaperLib.LimitSpace
