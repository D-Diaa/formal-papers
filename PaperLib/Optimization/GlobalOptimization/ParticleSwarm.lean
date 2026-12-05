module

public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Projected Particle Swarm Optimization

Deterministic and Hilbert-projected Particle Swarm Optimization (PSO) over finite nonempty
linearly ordered particle ensembles `ι` and real vector, normed, and inner product spaces `E`:

1. **Schedules and states**: `PaperLib.ParticleSwarm.SwarmCoeffs`,
   `PaperLib.ParticleSwarm.HasAdmissibleCoeffs`, and `PaperLib.ParticleSwarm.SwarmState`.
2. **Argmin and recursion**: `PaperLib.ParticleSwarm.bestParticleIdx`,
   `PaperLib.ParticleSwarm.swarmInit`, `PaperLib.ParticleSwarm.nextVel`,
   `PaperLib.ParticleSwarm.nextPos`, `PaperLib.ParticleSwarm.nextPBest`,
   `PaperLib.ParticleSwarm.nextGBest`, `PaperLib.ParticleSwarm.swarmStep`,
   `PaperLib.ParticleSwarm.swarmTrajectory`, `PaperLib.ParticleSwarm.swarmBestVal`,
   `PaperLib.ParticleSwarm.hilbertSwarmStep`, and `PaperLib.ParticleSwarm.hilbertSwarmTrajectory`
   via `GameTheory.hilbertProjection`.
3. **Invariants and termination**: antitone descent, dominance `f(gbest) ≤ f(pbest i) ≤ f(pos i)`,
   infimum attainment, feasibility persistence, consensus equilibrium, velocity/displacement bounds,
   and guarded termination `PaperLib.ParticleSwarm.IsTerminated` with `swarmBestVal` bridges.
4. **Witnesses**: admissibility on `Fin 2`, positive harmonic/plateau termination witnesses, and a
   two-step descending Hilbert-projected PSO trace on `[1, 2]² ⊂ EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.ParticleSwarm.SwarmCoeffs`, `PaperLib.ParticleSwarm.HasAdmissibleCoeffs`,
  `PaperLib.ParticleSwarm.SwarmState`, `PaperLib.ParticleSwarm.bestParticleIdx`,
  `PaperLib.ParticleSwarm.swarmInit`, `PaperLib.ParticleSwarm.nextVel`,
  `PaperLib.ParticleSwarm.nextPos`, `PaperLib.ParticleSwarm.nextPBest`,
  `PaperLib.ParticleSwarm.nextGBest`, `PaperLib.ParticleSwarm.swarmStep`,
  `PaperLib.ParticleSwarm.swarmTrajectory`, `PaperLib.ParticleSwarm.swarmBestVal`,
  `PaperLib.ParticleSwarm.hilbertSwarmStep`, `PaperLib.ParticleSwarm.hilbertSwarmTrajectory`.
- `PaperLib.ParticleSwarm.f_bestParticleIdx_eq_inf'`, `PaperLib.ParticleSwarm.f_bestParticleIdx_le`,
  `PaperLib.ParticleSwarm.bestParticleIdx_eq_iff`,
  `PaperLib.ParticleSwarm.f_swarmTrajectory_pbest_antitone`,
  `PaperLib.ParticleSwarm.f_swarmTrajectory_gbest_antitone`,
  `PaperLib.ParticleSwarm.swarmBestVal_antitone`,
  `PaperLib.ParticleSwarm.f_swarmTrajectory_gbest_le_pbest`,
  `PaperLib.ParticleSwarm.f_swarmTrajectory_pbest_le_pos`,
  `PaperLib.ParticleSwarm.swarmTrajectory_exists_pbest_eq_gbest`,
  `PaperLib.ParticleSwarm.f_swarmTrajectory_gbest_eq_inf'`,
  `PaperLib.ParticleSwarm.swarmTrajectory_pos_mem`,
  `PaperLib.ParticleSwarm.hilbertSwarmTrajectory_pos_mem`,
  `PaperLib.ParticleSwarm.swarmStep_eq_self_of_consensus`,
  `PaperLib.ParticleSwarm.hilbertSwarmStep_eq_self_of_consensus`,
  `PaperLib.ParticleSwarm.norm_nextVel_le_inertia`, `PaperLib.ParticleSwarm.norm_nextVel_le`,
  `PaperLib.ParticleSwarm.norm_nextPos_hilbertProjection_sub_le`,
  `PaperLib.ParticleSwarm.IsTerminated`, `PaperLib.ParticleSwarm.isTerminated_iff_of_antitone`,
  `PaperLib.ParticleSwarm.isTerminated_swarmBestVal_iff`,
  `PaperLib.ParticleSwarm.sampleSwarmCoeffs`, `PaperLib.ParticleSwarm.harmonicPlusOne`,
  `PaperLib.ParticleSwarm.plateauSeq`, `PaperLib.ParticleSwarm.unitSquareBox`,
  `PaperLib.ParticleSwarm.hilbertProjection_unitSquareBox_eq`,
  `PaperLib.ParticleSwarm.traceBestVal_strict_descent`,
  `PaperLib.ParticleSwarm.hilbertSwarmStep_unitSquareBox_eq_self`.
-/

public section

namespace PaperLib.ParticleSwarm

/-! ### Swarm coefficients, admissibility, and swarm states -/

section CoeffsAndState
variable {ι : Type*}

/-- Coefficient schedule for PSO over particle index type `ι`. -/
@[ext] structure SwarmCoeffs (ι : Type*) where
  /-- Iteration-dependent inertia weight `ω_k` at iteration `k`. -/
  inertia : ℕ → ℝ
  /-- Cognitive (personal-best) acceleration coefficient `c₁`. -/
  cognitive : ℝ
  /-- Social (global-best) acceleration coefficient `c₂`. -/
  social : ℝ
  /-- Cognitive random multiplier `r₁(k, i)` at iteration `k` for particle `i`. -/
  cogRand : ℕ → ι → ℝ
  /-- Social random multiplier `r₂(k, i)` at iteration `k` for particle `i`. -/
  socRand : ℕ → ι → ℝ

/-- Admissibility predicate for `c : SwarmCoeffs ι`: `inertia k ∈ (0, 1)`, `0 < cognitive`,
`0 < social`, and `cogRand k i, socRand k i ∈ [0, 1]`. -/
@[expose] def HasAdmissibleCoeffs (c : SwarmCoeffs ι) : Prop :=
  (∀ k, c.inertia k ∈ Set.Ioo 0 1) ∧ 0 < c.cognitive ∧ 0 < c.social ∧
    (∀ k i, c.cogRand k i ∈ Set.Icc 0 1) ∧ (∀ k i, c.socRand k i ∈ Set.Icc 0 1)

/-- Definitional equality for `PaperLib.ParticleSwarm.HasAdmissibleCoeffs`. -/
lemma hasAdmissibleCoeffs_def (c : SwarmCoeffs ι) : HasAdmissibleCoeffs c =
    ((∀ k, c.inertia k ∈ Set.Ioo 0 1) ∧ 0 < c.cognitive ∧ 0 < c.social ∧
      (∀ k i, c.cogRand k i ∈ Set.Icc 0 1) ∧ (∀ k i, c.socRand k i ∈ Set.Icc 0 1)) := rfl

/-- Logical equivalence unfolding `PaperLib.ParticleSwarm.HasAdmissibleCoeffs`. -/
@[grind =] lemma hasAdmissibleCoeffs_iff {c : SwarmCoeffs ι} : HasAdmissibleCoeffs c ↔
    (∀ k, c.inertia k ∈ Set.Ioo 0 1) ∧ 0 < c.cognitive ∧ 0 < c.social ∧
      (∀ k i, c.cogRand k i ∈ Set.Icc 0 1) ∧ (∀ k i, c.socRand k i ∈ Set.Icc 0 1) := Iff.rfl

/-- Inertia weights of an admissible schedule lie in `Set.Ioo 0 1`. -/
lemma HasAdmissibleCoeffs.inertia_mem_Ioo {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c) (k : ℕ) :
    c.inertia k ∈ Set.Ioo 0 1 := h.1 k

/-- Inertia weights of an admissible schedule are strictly positive. -/
lemma HasAdmissibleCoeffs.inertia_pos {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c) (k : ℕ) :
    0 < c.inertia k := (h.1 k).1

/-- Inertia weights of an admissible schedule are strictly less than `1`. -/
lemma HasAdmissibleCoeffs.inertia_lt_one {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c) (k : ℕ) :
    c.inertia k < 1 := (h.1 k).2

/-- Cognitive acceleration weight of an admissible schedule is strictly positive. -/
lemma HasAdmissibleCoeffs.cognitive_pos {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c) :
    0 < c.cognitive := h.2.1

/-- Social acceleration weight of an admissible schedule is strictly positive. -/
lemma HasAdmissibleCoeffs.social_pos {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c) :
    0 < c.social := h.2.2.1

/-- Cognitive random multipliers of an admissible schedule lie in `Set.Icc 0 1`. -/
lemma HasAdmissibleCoeffs.cogRand_mem_Icc {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c)
    (k : ℕ) (i : ι) : c.cogRand k i ∈ Set.Icc 0 1 := h.2.2.2.1 k i

/-- Cognitive random multipliers of an admissible schedule are nonnegative. -/
lemma HasAdmissibleCoeffs.cogRand_nonneg {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c)
    (k : ℕ) (i : ι) : 0 ≤ c.cogRand k i := (h.2.2.2.1 k i).1

/-- Cognitive random multipliers of an admissible schedule are at most `1`. -/
lemma HasAdmissibleCoeffs.cogRand_le_one {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c)
    (k : ℕ) (i : ι) : c.cogRand k i ≤ 1 := (h.2.2.2.1 k i).2

/-- Social random multipliers of an admissible schedule lie in `Set.Icc 0 1`. -/
lemma HasAdmissibleCoeffs.socRand_mem_Icc {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c)
    (k : ℕ) (i : ι) : c.socRand k i ∈ Set.Icc 0 1 := h.2.2.2.2 k i

/-- Social random multipliers of an admissible schedule are nonnegative. -/
lemma HasAdmissibleCoeffs.socRand_nonneg {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c)
    (k : ℕ) (i : ι) : 0 ≤ c.socRand k i := (h.2.2.2.2 k i).1

/-- Social random multipliers of an admissible schedule are at most `1`. -/
lemma HasAdmissibleCoeffs.socRand_le_one {c : SwarmCoeffs ι} (h : HasAdmissibleCoeffs c)
    (k : ℕ) (i : ι) : c.socRand k i ≤ 1 := (h.2.2.2.2 k i).2

/-- Instantaneous swarm state over particle index type `ι` and search space `E`. -/
@[ext] structure SwarmState (ι E : Type*) where
  /-- Current particle positions `Xᵢᵏ`. -/
  pos : ι → E
  /-- Current particle velocities `Vᵢᵏ`. -/
  vel : ι → E
  /-- Personal best positions `Pᵢᵏ` attained by each particle `i`. -/
  pbest : ι → E
  /-- Global best position `Gᵏ` attained across the swarm. -/
  gbest : E

end CoeffsAndState

/-! ### Canonical argmin with deterministic least-index tie-breaking -/

section CanonicalArgmin
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Canonical tie-breaking minimizer index selecting the least `i : ι` attaining
`Finset.univ.inf' Finset.univ_nonempty (f ∘ P)`. -/
noncomputable def bestParticleIdx (f : E → ℝ) (P : ι → E) : ι := by
  classical
  exact (Finset.univ.filter fun i ↦
      f (P i) = Finset.univ.inf' Finset.univ_nonempty (f ∘ P)).min' (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f ∘ P)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)

/-- `PaperLib.ParticleSwarm.bestParticleIdx` attains `Finset.univ.inf' Finset.univ_nonempty (f ∘
P)`. -/
theorem f_bestParticleIdx_eq_inf' (f : E → ℝ) (P : ι → E) :
    f (P (bestParticleIdx f P)) = Finset.univ.inf' Finset.univ_nonempty (f ∘ P) := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter fun i ↦
    f (P i) = Finset.univ.inf' Finset.univ_nonempty (f ∘ P)) (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f ∘ P)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Objective value at `bestParticleIdx f P` is at most `f (P i)` for every `i`. -/
theorem f_bestParticleIdx_le (f : E → ℝ) (P : ι → E) (i : ι) :
    f (P (bestParticleIdx f P)) ≤ f (P i) := by
  rw [f_bestParticleIdx_eq_inf' f P]; exact Finset.inf'_le (f ∘ P) (Finset.mem_univ i)

/-- Any minimizer `i` of `f ∘ P` across `ι` satisfies `bestParticleIdx f P ≤ i`. -/
theorem bestParticleIdx_le_of_forall_le {f : E → ℝ} {P : ι → E} {i : ι}
    (hmin : ∀ j : ι, f (P i) ≤ f (P j)) : bestParticleIdx f P ≤ i := by
  classical
  refine Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty (f ∘ P) fun j _ ↦ hmin j)
    (Finset.inf'_le (f ∘ P) (Finset.mem_univ i))

/-- Existence of a minimizer index equal to `PaperLib.ParticleSwarm.bestParticleIdx f P`. -/
theorem exists_eq_bestParticleIdx (f : E → ℝ) (P : ι → E) :
    ∃ i : ι, i = bestParticleIdx f P ∧ ∀ j : ι, f (P i) ≤ f (P j) :=
  ⟨bestParticleIdx f P, rfl, f_bestParticleIdx_le f P⟩

/-- Any index strictly smaller than `bestParticleIdx f P` has strictly larger objective value. -/
theorem f_bestParticleIdx_lt_of_lt {f : E → ℝ} {P : ι → E} {j : ι}
    (hj : j < bestParticleIdx f P) : f (P (bestParticleIdx f P)) < f (P j) := by
  by_contra hle; push Not at hle
  exact (not_le_of_gt hj)
    (bestParticleIdx_le_of_forall_le fun k ↦ hle.trans (f_bestParticleIdx_le f P k))

/-- `PaperLib.ParticleSwarm.bestParticleIdx f P` is the least minimizing index of `f ∘ P`. -/
theorem isLeast_bestParticleIdx (f : E → ℝ) (P : ι → E) :
    IsLeast {i : ι | ∀ j : ι, f (P i) ≤ f (P j)} (bestParticleIdx f P) :=
  ⟨fun j ↦ f_bestParticleIdx_le f P j, fun _ hi ↦ bestParticleIdx_le_of_forall_le hi⟩

/-- Unique characterization of `PaperLib.ParticleSwarm.bestParticleIdx`. -/
theorem bestParticleIdx_eq_iff {f : E → ℝ} {P : ι → E} {i : ι} :
    bestParticleIdx f P = i ↔ (∀ j : ι, f (P i) ≤ f (P j)) ∧ ∀ j < i, f (P i) < f (P j) := by
  refine ⟨?_, fun ⟨hmin, hstrict⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨f_bestParticleIdx_le f P, fun _ hj ↦ f_bestParticleIdx_lt_of_lt hj⟩
  · apply le_antisymm (bestParticleIdx_le_of_forall_le hmin)
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt (hstrict _ hlt)) (f_bestParticleIdx_le f P i)

/-- Strictly increasing objective transforms preserve `PaperLib.ParticleSwarm.bestParticleIdx`. -/
theorem bestParticleIdx_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g) (f : E → ℝ) (P : ι → E) :
    bestParticleIdx (g ∘ f) P = bestParticleIdx f P :=
  bestParticleIdx_eq_iff.mpr ⟨fun j ↦ hg.monotone (f_bestParticleIdx_le f P j),
    fun _ hj ↦ hg (f_bestParticleIdx_lt_of_lt hj)⟩

end CanonicalArgmin

/-! ### Single-step personal and global best updates -/

section BestUpdates

/-- Personal-best update: adopts candidate `x` when `f x < f p` and retains `p` otherwise. -/
noncomputable def nextPBest {E : Type*} (f : E → ℝ) (x p : E) : E := by
  classical exact if f x < f p then x else p

/-- When `f x < f p`, `PaperLib.ParticleSwarm.nextPBest` selects `x`. -/
theorem nextPBest_of_lt {E : Type*} {f : E → ℝ} {x p : E} (h : f x < f p) :
    nextPBest f x p = x := by classical simp [nextPBest, h]

/-- When `f p ≤ f x`, `PaperLib.ParticleSwarm.nextPBest` retains `p`. -/
theorem nextPBest_of_le {E : Type*} {f : E → ℝ} {x p : E} (h : f p ≤ f x) :
    nextPBest f x p = p := by classical simp [nextPBest, not_lt.mpr h]

/-- Objective value at `PaperLib.ParticleSwarm.nextPBest f x p` equals `min (f x) (f p)`. -/
theorem f_nextPBest_eq_min {E : Type*} (f : E → ℝ) (x p : E) :
    f (nextPBest f x p) = min (f x) (f p) := by
  by_cases h : f x < f p
  · rw [nextPBest_of_lt h, min_eq_left h.le]
  · rw [nextPBest_of_le (not_lt.mp h), min_eq_right (not_lt.mp h)]

/-- `PaperLib.ParticleSwarm.nextPBest` never worsens relative to candidate `x`. -/
theorem f_nextPBest_le_cand {E : Type*} (f : E → ℝ) (x p : E) : f (nextPBest f x p) ≤ f x :=
  (f_nextPBest_eq_min f x p).trans_le (min_le_left _ _)

/-- `PaperLib.ParticleSwarm.nextPBest` never worsens relative to incumbent `p`. -/
theorem f_nextPBest_le_curr {E : Type*} (f : E → ℝ) (x p : E) : f (nextPBest f x p) ≤ f p :=
  (f_nextPBest_eq_min f x p).trans_le (min_le_right _ _)

/-- `PaperLib.ParticleSwarm.nextPBest` preserves membership in any subset `S`. -/
theorem nextPBest_mem {E : Type*} {S : Set E} (f : E → ℝ) {x p : E} (hx : x ∈ S) (hp : p ∈ S) :
    nextPBest f x p ∈ S := by
  by_cases h : f x < f p <;> [rwa [nextPBest_of_lt h]; rwa [nextPBest_of_le (not_lt.mp h)]]

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Global-best update: adopts `P (bestParticleIdx f P)` when it strictly improves on `g`. -/
noncomputable def nextGBest (f : E → ℝ) (P : ι → E) (g : E) : E := by
  classical exact if f (P (bestParticleIdx f P)) < f g then P (bestParticleIdx f P) else g

/-- When `P (bestParticleIdx f P)` strictly improves on `g`, `nextGBest` selects it. -/
theorem nextGBest_of_lt {f : E → ℝ} {P : ι → E} {g : E}
    (h : f (P (bestParticleIdx f P)) < f g) : nextGBest f P g = P (bestParticleIdx f P) := by
  classical simp [nextGBest, h]

/-- When no personal best strictly improves on `g`, `PaperLib.ParticleSwarm.nextGBest`
retains `g`. -/
theorem nextGBest_of_le {f : E → ℝ} {P : ι → E} {g : E}
    (h : f g ≤ f (P (bestParticleIdx f P))) : nextGBest f P g = g := by
  classical simp [nextGBest, not_lt.mpr h]

/-- Objective value at `nextGBest f P g` equals `min (f (P (bestParticleIdx f P))) (f g)`. -/
theorem f_nextGBest_eq_min (f : E → ℝ) (P : ι → E) (g : E) :
    f (nextGBest f P g) = min (f (P (bestParticleIdx f P))) (f g) := by
  by_cases h : f (P (bestParticleIdx f P)) < f g
  · rw [nextGBest_of_lt h, min_eq_left h.le]
  · rw [nextGBest_of_le (not_lt.mp h), min_eq_right (not_lt.mp h)]

/-- `PaperLib.ParticleSwarm.nextGBest` achieves at most `f (P i)` for every particle `i : ι`. -/
theorem f_nextGBest_le_pbest (f : E → ℝ) (P : ι → E) (g : E) (i : ι) :
    f (nextGBest f P g) ≤ f (P i) :=
  (f_nextGBest_eq_min f P g).trans_le ((min_le_left _ _).trans (f_bestParticleIdx_le f P i))

/-- `PaperLib.ParticleSwarm.nextGBest` never worsens relative to incumbent `g`. -/
theorem f_nextGBest_le_curr (f : E → ℝ) (P : ι → E) (g : E) : f (nextGBest f P g) ≤ f g :=
  (f_nextGBest_eq_min f P g).trans_le (min_le_right _ _)

/-- `PaperLib.ParticleSwarm.nextGBest` preserves membership in any subset `S`. -/
theorem nextGBest_mem {S : Set E} (f : E → ℝ) {P : ι → E} {g : E}
    (hP : ∀ i : ι, P i ∈ S) (hg : g ∈ S) : nextGBest f P g ∈ S := by
  by_cases h : f (P (bestParticleIdx f P)) < f g
  · rw [nextGBest_of_lt h]; exact hP (bestParticleIdx f P)
  · rwa [nextGBest_of_le (not_lt.mp h)]

end BestUpdates

/-! ### Projected PSO recursion and Hilbert specialization -/

section SwarmRecursion

/-- Step 0 initialization of a PSO swarm from `X₀` and `V₀`. -/
@[expose] noncomputable def swarmInit {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : E → ℝ) (X₀ V₀ : ι → E) : SwarmState ι E :=
  { pos := X₀, vel := V₀, pbest := X₀, gbest := X₀ (bestParticleIdx f X₀) }

section InitSimp
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
/-- Initial positions equal `X₀`. -/
@[simp, grind =] lemma swarmInit_pos (f : E → ℝ) (X₀ V₀ : ι → E) :
    (swarmInit f X₀ V₀).pos = X₀ := rfl

/-- Initial velocities equal `V₀`. -/
@[simp, grind =] lemma swarmInit_vel (f : E → ℝ) (X₀ V₀ : ι → E) :
    (swarmInit f X₀ V₀).vel = V₀ := rfl

/-- Initial personal bests equal `X₀`. -/
@[simp, grind =] lemma swarmInit_pbest (f : E → ℝ) (X₀ V₀ : ι → E) :
    (swarmInit f X₀ V₀).pbest = X₀ := rfl

/-- Initial global best equals `X₀ (bestParticleIdx f X₀)`. -/
@[simp, grind =] lemma swarmInit_gbest (f : E → ℝ) (X₀ V₀ : ι → E) :
    (swarmInit f X₀ V₀).gbest = X₀ (bestParticleIdx f X₀) := rfl
end InitSimp

section VectorSpaceRecursion
variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- PSO velocity update at iteration `k` from state `s` for particle `i`. -/
@[expose] def nextVel (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) (i : ι) : E :=
  c.inertia k • s.vel i + (c.cognitive * c.cogRand k i) • (s.pbest i - s.pos i) +
    (c.social * c.socRand k i) • (s.gbest - s.pos i)

/-- Pointwise evaluation formula for `PaperLib.ParticleSwarm.nextVel`. -/
@[simp, grind =] lemma nextVel_apply (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) (i : ι) :
    nextVel c k s i = c.inertia k • s.vel i +
      (c.cognitive * c.cogRand k i) • (s.pbest i - s.pos i) +
      (c.social * c.socRand k i) • (s.gbest - s.pos i) := rfl

/-- Projected PSO position update `projS (s.pos i + nextVel c k s i)`. -/
@[expose]
def nextPos (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) (i : ι) : E :=
  projS (s.pos i + nextVel c k s i)

/-- Definitional formula for `PaperLib.ParticleSwarm.nextPos`. -/
theorem nextPos_def (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) (i : ι) :
    nextPos projS c k s i = projS (s.pos i + nextVel c k s i) := rfl

/-- If `Set.range projS ⊆ S`, then `PaperLib.ParticleSwarm.nextPos` lands in `S`. -/
theorem nextPos_mem {S : Set E} {projS : E → E} (hproj : Set.range projS ⊆ S)
    (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) (i : ι) :
    nextPos projS c k s i ∈ S := hproj ⟨s.pos i + nextVel c k s i, rfl⟩

variable [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Single projected PSO transition step updating position, velocity, personal bests, and global
best. -/
@[expose] noncomputable def swarmStep (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) : SwarmState ι E :=
  let v' := nextVel c k s; let x' := nextPos projS c k s
  let p' := fun i ↦ nextPBest f (x' i) (s.pbest i)
  { pos := x', vel := v', pbest := p', gbest := nextGBest f p' s.gbest }

/-- Positions after one `PaperLib.ParticleSwarm.swarmStep`. -/
@[simp, grind =] lemma swarmStep_pos (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) : (swarmStep f projS c k s).pos = nextPos projS c k s := rfl

/-- Velocities after one `PaperLib.ParticleSwarm.swarmStep`. -/
@[simp, grind =] lemma swarmStep_vel (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) : (swarmStep f projS c k s).vel = nextVel c k s := rfl

/-- Personal bests after one `PaperLib.ParticleSwarm.swarmStep`. -/
@[simp, grind =] lemma swarmStep_pbest (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) (i : ι) :
    (swarmStep f projS c k s).pbest i = nextPBest f (nextPos projS c k s i) (s.pbest i) := rfl

/-- Global best after one `PaperLib.ParticleSwarm.swarmStep`. -/
@[simp, grind =] lemma swarmStep_gbest (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) : (swarmStep f projS c k s).gbest =
      nextGBest f (fun i ↦ nextPBest f (nextPos projS c k s i) (s.pbest i)) s.gbest := rfl

/-- Projected PSO trajectory `k ↦ s_k` initialized at `(X₀, V₀)` via `swarmStep`. -/
@[expose] noncomputable def swarmTrajectory (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) : ℕ → SwarmState ι E
  | 0 => swarmInit f X₀ V₀
  | k + 1 => swarmStep f projS c k (swarmTrajectory f projS c X₀ V₀ k)

/-- Step 0 state of `PaperLib.ParticleSwarm.swarmTrajectory`. -/
@[simp, grind =] lemma swarmTrajectory_zero (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) : swarmTrajectory f projS c X₀ V₀ 0 = swarmInit f X₀ V₀ := rfl

/-- Step `k + 1` transition of `PaperLib.ParticleSwarm.swarmTrajectory`. -/
@[simp, grind =] lemma swarmTrajectory_succ (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) : swarmTrajectory f projS c X₀ V₀ (k + 1) =
      swarmStep f projS c k (swarmTrajectory f projS c X₀ V₀ k) := rfl

/-- Sequence of global-best objective values along `PaperLib.ParticleSwarm.swarmTrajectory`. -/
@[expose] noncomputable def swarmBestVal (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) : ℝ := f (swarmTrajectory f projS c X₀ V₀ k).gbest

/-- Pointwise evaluation formula for `PaperLib.ParticleSwarm.swarmBestVal`. -/
@[simp, grind =] lemma swarmBestVal_apply (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) :
    swarmBestVal f projS c X₀ V₀ k = f (swarmTrajectory f projS c X₀ V₀ k).gbest := rfl
end VectorSpaceRecursion

section HilbertSpecialization
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single Hilbert-projected PSO transition step onto a nonempty complete convex set `K`. -/
@[expose] noncomputable def hilbertSwarmStep (f : E → ℝ) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) : SwarmState ι E :=
  swarmStep f (GameTheory.hilbertProjection K hne hcomp hconv) c k s

/-- Definitional formula for `PaperLib.ParticleSwarm.hilbertSwarmStep`. -/
theorem hilbertSwarmStep_def (f : E → ℝ) (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) :
    hilbertSwarmStep f K hne hcomp hconv c k s =
      swarmStep f (GameTheory.hilbertProjection K hne hcomp hconv) c k s := rfl

/-- Hilbert-projected PSO trajectory onto a nonempty complete convex set `K`. -/
@[expose] noncomputable def hilbertSwarmTrajectory (f : E → ℝ) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E)
    (k : ℕ) : SwarmState ι E :=
  swarmTrajectory f (GameTheory.hilbertProjection K hne hcomp hconv) c X₀ V₀ k

/-- Definitional formula for `PaperLib.ParticleSwarm.hilbertSwarmTrajectory`. -/
theorem hilbertSwarmTrajectory_def (f : E → ℝ) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) (k : ℕ) :
    hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ k =
      swarmTrajectory f (GameTheory.hilbertProjection K hne hcomp hconv) c X₀ V₀ k := rfl

/-- Step 0 state of `PaperLib.ParticleSwarm.hilbertSwarmTrajectory`. -/
@[simp, grind =] lemma hilbertSwarmTrajectory_zero (f : E → ℝ) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) :
    hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ 0 = swarmInit f X₀ V₀ := rfl

/-- Step `k + 1` transition of `PaperLib.ParticleSwarm.hilbertSwarmTrajectory`. -/
@[simp, grind =] lemma hilbertSwarmTrajectory_succ (f : E → ℝ) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) (k : ℕ) :
    hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ (k + 1) =
      hilbertSwarmStep f K hne hcomp hconv c k
        (hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ k) := rfl
end HilbertSpecialization
end SwarmRecursion

/-! ### Monotonicity, dominance hierarchy, and feasibility persistence -/

section MonotonicityAndFeasibility
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] [AddCommGroup E] [Module ℝ E]

/-- Each particle's personal-best objective value is antitone across PSO iterations. -/
theorem f_swarmTrajectory_pbest_antitone (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (i : ι) :
    Antitone fun k ↦ f ((swarmTrajectory f projS c X₀ V₀ k).pbest i) :=
  antitone_nat_of_succ_le fun _ ↦ by
    rw [swarmTrajectory_succ, swarmStep_pbest]; exact f_nextPBest_le_curr f _ _

/-- The global-best objective value is antitone across PSO iterations. -/
theorem f_swarmTrajectory_gbest_antitone (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) : Antitone fun k ↦ f ((swarmTrajectory f projS c X₀ V₀ k).gbest) :=
  antitone_nat_of_succ_le fun _ ↦ by
    rw [swarmTrajectory_succ, swarmStep_gbest]; exact f_nextGBest_le_curr f _ _

/-- `PaperLib.ParticleSwarm.swarmBestVal` is antitone across PSO iterations. -/
theorem swarmBestVal_antitone (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) :
    Antitone (swarmBestVal f projS c X₀ V₀) := f_swarmTrajectory_gbest_antitone f projS c X₀ V₀

/-- At every iteration `k` and particle `i`, `f (gbest) ≤ f (pbest i)`. -/
theorem f_swarmTrajectory_gbest_le_pbest (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) (i : ι) :
    f ((swarmTrajectory f projS c X₀ V₀ k).gbest) ≤
      f ((swarmTrajectory f projS c X₀ V₀ k).pbest i) := by
  cases k with
  | zero => simp only [swarmTrajectory_zero, swarmInit_gbest, swarmInit_pbest]
            exact f_bestParticleIdx_le f X₀ i
  | succ k => simp only [swarmTrajectory_succ, swarmStep_gbest, swarmStep_pbest]
              exact f_nextGBest_le_pbest f _ _ i

/-- At every iteration `k` and particle `i`, `f (pbest i) ≤ f (pos i)`. -/
theorem f_swarmTrajectory_pbest_le_pos (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) (i : ι) :
    f ((swarmTrajectory f projS c X₀ V₀ k).pbest i) ≤
      f ((swarmTrajectory f projS c X₀ V₀ k).pos i) := by
  cases k with
  | zero => simp
  | succ k => simp only [swarmTrajectory_succ, swarmStep_pbest, swarmStep_pos]
              exact f_nextPBest_le_cand f _ _

/-- At every iteration `k` and particle `i`, `f (gbest) ≤ f (pos i)`. -/
theorem f_swarmTrajectory_gbest_le_pos (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) (i : ι) :
    f ((swarmTrajectory f projS c X₀ V₀ k).gbest) ≤
      f ((swarmTrajectory f projS c X₀ V₀ k).pos i) :=
  (f_swarmTrajectory_gbest_le_pbest f projS c X₀ V₀ k i).trans
    (f_swarmTrajectory_pbest_le_pos f projS c X₀ V₀ k i)

/-- At every iteration `k`, `gbest` equals `pbest j` for some particle `j : ι`. -/
theorem swarmTrajectory_exists_pbest_eq_gbest (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) :
    ∃ j : ι, (swarmTrajectory f projS c X₀ V₀ k).gbest =
      (swarmTrajectory f projS c X₀ V₀ k).pbest j := by
  induction k with
  | zero => exact ⟨bestParticleIdx f X₀, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    let s := swarmTrajectory f projS c X₀ V₀ k
    let p' : ι → E := fun i ↦ nextPBest f (nextPos projS c k s i) (s.pbest i)
    let iStar := bestParticleIdx f p'
    by_cases hlt : f (p' iStar) < f s.gbest
    · exact ⟨iStar, by simpa [s, p', iStar] using nextGBest_of_lt (f := f) (P := p') hlt⟩
    · have hnot : ¬ f (nextPos projS c k s j) < f (s.pbest j) := fun hc ↦ by
        have h1 := f_bestParticleIdx_le f p' j
        have h2 : f (p' j) < f (s.pbest j) := by simpa [p', nextPBest_of_lt hc] using hc
        linarith [congrArg f hj.symm]
      refine ⟨j, ?_⟩; change nextGBest f p' s.gbest = p' j
      rw [nextGBest_of_le (not_lt.mp hlt)]; dsimp only [p']
      rw [nextPBest_of_le (not_lt.mp hnot), hj]

/-- At every iteration `k`, `f (gbest)` equals the minimum of `f ∘ pbest` across `ι`. -/
theorem f_swarmTrajectory_gbest_eq_inf' (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (k : ℕ) :
    f ((swarmTrajectory f projS c X₀ V₀ k).gbest) = Finset.univ.inf' Finset.univ_nonempty
      (f ∘ (swarmTrajectory f projS c X₀ V₀ k).pbest) := by
  obtain ⟨j, hj⟩ := swarmTrajectory_exists_pbest_eq_gbest f projS c X₀ V₀ k
  exact le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      f_swarmTrajectory_gbest_le_pbest f projS c X₀ V₀ k i)
    (hj ▸ Finset.inf'_le (f ∘ (swarmTrajectory f projS c X₀ V₀ k).pbest) (Finset.mem_univ j))

/-- At step `k + 1`, particle positions belong to `S` whenever `Set.range projS ⊆ S`. -/
theorem swarmTrajectory_pos_mem_succ {S : Set E} {projS : E → E} (hproj : Set.range projS ⊆ S)
    (f : E → ℝ) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) (k : ℕ) (i : ι) :
    (swarmTrajectory f projS c X₀ V₀ (k + 1)).pos i ∈ S := by
  rw [swarmTrajectory_succ, swarmStep_pos]; exact nextPos_mem hproj c k _ i

private lemma swarmTrajectory_mem_aux {S : Set E} {projS : E → E} (hproj : Set.range projS ⊆ S)
    {X₀ : ι → E} (hX₀ : ∀ i, X₀ i ∈ S) (f : E → ℝ) (c : SwarmCoeffs ι) (V₀ : ι → E) (k : ℕ) :
    (∀ i, (swarmTrajectory f projS c X₀ V₀ k).pos i ∈ S) ∧
      (∀ i, (swarmTrajectory f projS c X₀ V₀ k).pbest i ∈ S) ∧
      (swarmTrajectory f projS c X₀ V₀ k).gbest ∈ S := by
  induction k with
  | zero => exact ⟨hX₀, hX₀, hX₀ (bestParticleIdx f X₀)⟩
  | succ k ih =>
    rcases ih with ⟨_, ihp, ihg⟩
    refine ⟨fun i ↦ swarmTrajectory_pos_mem_succ hproj f c X₀ V₀ k i,
      fun i ↦ nextPBest_mem f (nextPos_mem hproj c k _ i) (ihp i), ?_⟩
    rw [swarmTrajectory_succ, swarmStep_gbest]
    exact nextGBest_mem f (fun i ↦ nextPBest_mem f (nextPos_mem hproj c k _ i) (ihp i)) ihg

/-- Feasibility persistence of particle positions along `PaperLib.ParticleSwarm.swarmTrajectory`. -/
theorem swarmTrajectory_pos_mem {S : Set E} {projS : E → E} (hproj : Set.range projS ⊆ S)
    {X₀ : ι → E} (hX₀ : ∀ i, X₀ i ∈ S) (f : E → ℝ) (c : SwarmCoeffs ι) (V₀ : ι → E)
    (k : ℕ) (i : ι) : (swarmTrajectory f projS c X₀ V₀ k).pos i ∈ S :=
  (swarmTrajectory_mem_aux hproj hX₀ f c V₀ k).1 i

/-- Feasibility persistence of personal bests along `PaperLib.ParticleSwarm.swarmTrajectory`. -/
theorem swarmTrajectory_pbest_mem {S : Set E} {projS : E → E} (hproj : Set.range projS ⊆ S)
    {X₀ : ι → E} (hX₀ : ∀ i, X₀ i ∈ S) (f : E → ℝ) (c : SwarmCoeffs ι) (V₀ : ι → E)
    (k : ℕ) (i : ι) : (swarmTrajectory f projS c X₀ V₀ k).pbest i ∈ S :=
  (swarmTrajectory_mem_aux hproj hX₀ f c V₀ k).2.1 i

/-- Feasibility persistence of global best along `PaperLib.ParticleSwarm.swarmTrajectory`. -/
theorem swarmTrajectory_gbest_mem {S : Set E} {projS : E → E} (hproj : Set.range projS ⊆ S)
    {X₀ : ι → E} (hX₀ : ∀ i, X₀ i ∈ S) (f : E → ℝ) (c : SwarmCoeffs ι) (V₀ : ι → E)
    (k : ℕ) : (swarmTrajectory f projS c X₀ V₀ k).gbest ∈ S :=
  (swarmTrajectory_mem_aux hproj hX₀ f c V₀ k).2.2

end MonotonicityAndFeasibility

section HilbertFeasibility
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma range_hilbertProjection_subset {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) : Set.range (GameTheory.hilbertProjection K hne hcomp hconv) ⊆ K :=
  Set.range_subset_iff.mpr (GameTheory.hilbertProjection_mem K hne hcomp hconv)

/-- At step `k + 1`, positions of `hilbertSwarmTrajectory` unconditionally lie in `K`. -/
theorem hilbertSwarmTrajectory_pos_mem_succ (f : E → ℝ) {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) (k : ℕ)
    (i : ι) : (hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ (k + 1)).pos i ∈ K :=
  swarmTrajectory_pos_mem_succ (range_hilbertProjection_subset hne hcomp hconv) f c X₀ V₀ k i

/-- Feasibility persistence of particle positions in `K` along `hilbertSwarmTrajectory`. -/
theorem hilbertSwarmTrajectory_pos_mem (f : E → ℝ) {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) {X₀ : ι → E}
    (hX₀ : ∀ i, X₀ i ∈ K) (V₀ : ι → E) (k : ℕ) (i : ι) :
    (hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ k).pos i ∈ K :=
  swarmTrajectory_pos_mem (range_hilbertProjection_subset hne hcomp hconv) hX₀ f c V₀ k i

/-- Feasibility persistence of personal bests in `K` along `hilbertSwarmTrajectory`. -/
theorem hilbertSwarmTrajectory_pbest_mem (f : E → ℝ) {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) {X₀ : ι → E}
    (hX₀ : ∀ i, X₀ i ∈ K) (V₀ : ι → E) (k : ℕ) (i : ι) :
    (hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ k).pbest i ∈ K :=
  swarmTrajectory_pbest_mem (range_hilbertProjection_subset hne hcomp hconv) hX₀ f c V₀ k i

/-- Feasibility persistence of global best in `K` along `hilbertSwarmTrajectory`. -/
theorem hilbertSwarmTrajectory_gbest_mem (f : E → ℝ) {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) {X₀ : ι → E}
    (hX₀ : ∀ i, X₀ i ∈ K) (V₀ : ι → E) (k : ℕ) :
    (hilbertSwarmTrajectory f K hne hcomp hconv c X₀ V₀ k).gbest ∈ K :=
  swarmTrajectory_gbest_mem (range_hilbertProjection_subset hne hcomp hconv) hX₀ f c V₀ k

end HilbertFeasibility

/-! ### Consensus equilibrium and normed velocity bounds -/

section Consensus
variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Under `s.pos i = s.pbest i` and `s.pos i = s.gbest`, velocity reduces to
`c.inertia k • s.vel i`. -/
theorem nextVel_eq_inertia_smul_of_consensus (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E)
    {i : ι} (hp : s.pos i = s.pbest i) (hg : s.pos i = s.gbest) :
    nextVel c k s i = c.inertia k • s.vel i := by simp [nextVel_apply, ← hp, ← hg]

/-- At consensus with zero velocity, `PaperLib.ParticleSwarm.nextVel c k s i = 0`. -/
theorem nextVel_eq_zero_of_consensus (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) {i : ι}
    (hp : s.pos i = s.pbest i) (hg : s.pos i = s.gbest) (hv : s.vel i = 0) :
    nextVel c k s i = 0 := by
  rw [nextVel_eq_inertia_smul_of_consensus c k s hp hg, hv, smul_zero]

/-- At consensus with zero velocity, if `projS s.gbest = s.gbest`, then `nextPos` equals
`s.gbest`. -/
theorem nextPos_eq_gbest_of_consensus {projS : E → E} (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) {i : ι} (hp : s.pos i = s.pbest i) (hg : s.pos i = s.gbest)
    (hv : s.vel i = 0) (hfix : projS s.gbest = s.gbest) :
    nextPos projS c k s i = s.gbest := by
  rw [nextPos_def, nextVel_eq_zero_of_consensus c k s hp hg hv, add_zero, hg, hfix]

variable [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Full-swarm consensus equilibrium: if `s.gbest ∈ S`, `projS` fixes `S`, and all particles
coincide at `s.gbest` with zero velocity, then `PaperLib.ParticleSwarm.swarmStep` fixes `s`. -/
theorem swarmStep_eq_self_of_consensus (f : E → ℝ) {S : Set E} {projS : E → E}
    (hfix : ∀ x ∈ S, projS x = x) (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E)
    (hg_mem : s.gbest ∈ S)
    (hcons : ∀ i : ι, s.pos i = s.pbest i ∧ s.pos i = s.gbest ∧ s.vel i = 0) :
    swarmStep f projS c k s = s := by
  have hx' : ∀ i, nextPos projS c k s i = s.pos i := fun i ↦ by
    rcases hcons i with ⟨hp, hg, hv⟩
    rw [nextPos_eq_gbest_of_consensus c k s hp hg hv (hfix s.gbest hg_mem), hg]
  have hp' : (fun i ↦ nextPBest f (nextPos projS c k s i) (s.pbest i)) = s.pbest :=
    funext fun i ↦ by rcases hcons i with ⟨hp, _, _⟩; rw [hx' i, hp, nextPBest_of_le le_rfl]
  ext i
  · exact hx' i
  · rcases hcons i with ⟨hp, hg, hv⟩
    rw [swarmStep_vel, nextVel_eq_zero_of_consensus c k s hp hg hv, hv]
  · exact congrFun hp' i
  · rw [swarmStep_gbest, hp']
    exact nextGBest_of_le
      (by obtain ⟨hp, hg, _⟩ := hcons (bestParticleIdx f s.pbest); rw [← hp, hg])

/-- A swarm initialized at a common feasible point `x₀ ∈ S` with zero velocities remains at
`swarmInit f X₀ V₀` for all steps `k`. -/
theorem swarmTrajectory_eq_swarmInit_of_consensus (f : E → ℝ) {S : Set E} {projS : E → E}
    (hfix : ∀ x ∈ S, projS x = x) (c : SwarmCoeffs ι) {X₀ V₀ : ι → E} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hX₀ : ∀ i : ι, X₀ i = x₀) (hV₀ : ∀ i : ι, V₀ i = 0) (k : ℕ) :
    swarmTrajectory f projS c X₀ V₀ k = swarmInit f X₀ V₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [swarmTrajectory_succ, ih]
    refine swarmStep_eq_self_of_consensus f hfix c k (swarmInit f X₀ V₀) ?_ fun i ↦ ?_
    · simp [hX₀ (bestParticleIdx f X₀), hx₀]
    · simp [hX₀ i, hX₀ (bestParticleIdx f X₀), hV₀ i]

end Consensus

section NormedBounds

/-- Inertia-weighted norm bound on `PaperLib.ParticleSwarm.nextVel` under admissible
coefficients. -/
theorem norm_nextVel_le_inertia {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : SwarmCoeffs ι} (hc : HasAdmissibleCoeffs c) (k : ℕ) (s : SwarmState ι E) (i : ι) :
    ‖nextVel c k s i‖ ≤ c.inertia k * ‖s.vel i‖ +
      c.cognitive * ‖s.pbest i - s.pos i‖ + c.social * ‖s.gbest - s.pos i‖ := by
  rw [nextVel_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_of_nonneg (hc.inertia_pos k).le]
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc.cognitive_pos.le (hc.cogRand_nonneg k i))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.cognitive_pos.le (hc.cogRand_le_one k i)) (norm_nonneg _)
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc.social_pos.le (hc.socRand_nonneg k i))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.social_pos.le (hc.socRand_le_one k i)) (norm_nonneg _)

/-- Unit-bounded velocity norm estimate under admissible coefficients. -/
theorem norm_nextVel_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : SwarmCoeffs ι} (hc : HasAdmissibleCoeffs c) (k : ℕ) (s : SwarmState ι E) (i : ι) :
    ‖nextVel c k s i‖ ≤
      ‖s.vel i‖ + c.cognitive * ‖s.pbest i - s.pos i‖ + c.social * ‖s.gbest - s.pos i‖ := by
  have hw : c.inertia k * ‖s.vel i‖ ≤ ‖s.vel i‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (hc.inertia_lt_one k).le
  linarith [norm_nextVel_le_inertia hc k s i]

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Consensus equilibrium for `PaperLib.ParticleSwarm.hilbertSwarmStep` on a nonempty complete
convex feasible set `K`. -/
theorem hilbertSwarmStep_eq_self_of_consensus [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : E → ℝ) {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (c : SwarmCoeffs ι) (k : ℕ) (s : SwarmState ι E) (hg_mem : s.gbest ∈ K)
    (hcons : ∀ i : ι, s.pos i = s.pbest i ∧ s.pos i = s.gbest ∧ s.vel i = 0) :
    hilbertSwarmStep f K hne hcomp hconv c k s = s :=
  swarmStep_eq_self_of_consensus f
    (fun _ hz ↦ GameTheory.hilbertProjection_eq_self hne hcomp hconv hz) c k s hg_mem hcons

/-- Non-expansiveness of `GameTheory.hilbertProjection` bounds projected displacement from
`s.pos i ∈ K` by `‖nextVel c k s i‖`. -/
theorem norm_nextPos_hilbertProjection_sub_le {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : SwarmCoeffs ι) (k : ℕ)
    (s : SwarmState ι E) {i : ι} (hpos : s.pos i ∈ K) :
    ‖nextPos (GameTheory.hilbertProjection K hne hcomp hconv) c k s i - s.pos i‖ ≤
      ‖nextVel c k s i‖ := by
  rw [nextPos_def]
  simpa [GameTheory.hilbertProjection_eq_self hne hcomp hconv hpos, dist_eq_norm] using
    (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
      (s.pos i + nextVel c k s i) (s.pos i)

end NormedBounds

/-! ### Guarded stopping criterion and `swarmBestVal` bridges -/

section StoppingCriterion

/-- Guarded PSO stopping criterion with stagnation window `M` and maximum iteration limit
`Kmax`: terminates at step `k` if `Kmax ≤ k` or if `M ≤ k` and `g k = g (k - M)`. -/
@[expose] def IsTerminated (M Kmax : ℕ) (g : ℕ → ℝ) (k : ℕ) : Prop :=
  Kmax ≤ k ∨ (M ≤ k ∧ g k = g (k - M))

/-- Definitional equality for `PaperLib.ParticleSwarm.IsTerminated`. -/
lemma isTerminated_def (M Kmax : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    IsTerminated M Kmax g k = (Kmax ≤ k ∨ (M ≤ k ∧ g k = g (k - M))) := rfl

/-- Logical equivalence unfolding `PaperLib.ParticleSwarm.IsTerminated`. -/
@[simp, grind =] lemma isTerminated_iff {M Kmax : ℕ} {g : ℕ → ℝ} {k : ℕ} :
    IsTerminated M Kmax g k ↔ Kmax ≤ k ∨ (M ≤ k ∧ g k = g (k - M)) := Iff.rfl

/-- Reaching or exceeding the maximum iteration cap `Kmax` triggers termination. -/
theorem isTerminated_of_maxIters (M : ℕ) {Kmax k : ℕ} (g : ℕ → ℝ) (hk : Kmax ≤ k) :
    IsTerminated M Kmax g k := Or.inl hk

/-- Termination holds at `k = Kmax`. -/
theorem isTerminated_self (M Kmax : ℕ) (g : ℕ → ℝ) : IsTerminated M Kmax g Kmax := Or.inl le_rfl

/-- Guarded stagnation over a window of length `M` triggers termination. -/
theorem isTerminated_of_stagnation (Kmax : ℕ) {M k : ℕ} {g : ℕ → ℝ} (hM : M ≤ k)
    (hstag : g k = g (k - M)) : IsTerminated M Kmax g k := Or.inr ⟨hM, hstag⟩

/-- Window constancy equivalence for antitone sequences on `[m, k]` with `m ≤ k`. -/
theorem eq_of_le_iff_forall_mem_Icc_of_antitone {g : ℕ → ℝ} (hg : Antitone g) {m k : ℕ}
    (hm : m ≤ k) : g k = g m ↔ ∀ j ∈ Set.Icc m k, g j = g k :=
  ⟨fun h _ hj ↦ le_antisymm (h ▸ hg hj.1) (hg hj.2), fun h ↦ (h m ⟨le_rfl, hm⟩).symm⟩

/-- Full sliding-window characterization of `PaperLib.ParticleSwarm.IsTerminated` for
antitone `g`. -/
theorem isTerminated_iff_of_antitone {g : ℕ → ℝ} (hg : Antitone g) (M Kmax k : ℕ) :
    IsTerminated M Kmax g k ↔ Kmax ≤ k ∨ (M ≤ k ∧ ∀ j ∈ Set.Icc (k - M) k, g j = g k) := by
  rw [isTerminated_iff, eq_of_le_iff_forall_mem_Icc_of_antitone hg (Nat.sub_le k M)]

/-- A strictly antitone sequence with positive window `0 < M` never terminates before `Kmax`. -/
theorem not_isTerminated_of_strictAnti {g : ℕ → ℝ} (hg : StrictAnti g) {M Kmax k : ℕ} (hM : 0 < M)
    (hk : k < Kmax) : ¬ IsTerminated M Kmax g k := by
  rintro (hmax | ⟨hle, heq⟩)
  · exact (not_le_of_gt hk) hmax
  · exact ne_of_lt (hg (Nat.sub_lt (lt_of_lt_of_le hM hle) hM)) heq

/-- Every sequence terminates at some iteration `k ≤ Kmax`. -/
theorem exists_le_isTerminated (M Kmax : ℕ) (g : ℕ → ℝ) :
    ∃ k ≤ Kmax, IsTerminated M Kmax g k := ⟨Kmax, le_rfl, isTerminated_self M Kmax g⟩

/-- Exact sliding-window characterization of termination for
`PaperLib.ParticleSwarm.swarmBestVal`. -/
theorem isTerminated_swarmBestVal_iff {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (projS : E → E) (c : SwarmCoeffs ι)
    (X₀ V₀ : ι → E) (M Kmax k : ℕ) :
    IsTerminated M Kmax (swarmBestVal f projS c X₀ V₀) k ↔
      Kmax ≤ k ∨ (M ≤ k ∧ ∀ j ∈ Set.Icc (k - M) k,
        swarmBestVal f projS c X₀ V₀ j = swarmBestVal f projS c X₀ V₀ k) :=
  isTerminated_iff_of_antitone (swarmBestVal_antitone f projS c X₀ V₀) M Kmax k

/-- Existence of a termination step `k ≤ Kmax` for `PaperLib.ParticleSwarm.swarmBestVal`. -/
theorem exists_le_isTerminated_swarmBestVal {ι E : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (projS : E → E)
    (c : SwarmCoeffs ι) (X₀ V₀ : ι → E) (M Kmax : ℕ) :
    ∃ k ≤ Kmax, IsTerminated M Kmax (swarmBestVal f projS c X₀ V₀) k :=
  exists_le_isTerminated M Kmax _

end StoppingCriterion

/-! ### Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

/-- Concrete non-constant admissible PSO coefficient schedule on `Fin 2`. -/
noncomputable def sampleSwarmCoeffs : SwarmCoeffs (Fin 2) where
  inertia k := 1 / 2 + 1 / ((k : ℝ) + 3)
  cognitive := 3 / 2; social := 2
  cogRand _ i := if i = 0 then 1 / 2 else 3 / 4
  socRand _ i := if i = 0 then 1 / 4 else 1 / 2

/-- Positive admissibility witness on `Fin 2`. -/
theorem hasAdmissibleCoeffs_sampleSwarmCoeffs : HasAdmissibleCoeffs sampleSwarmCoeffs := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, by norm_num [sampleSwarmCoeffs], by norm_num [sampleSwarmCoeffs],
    fun _ i ↦ ?_, fun _ i ↦ ?_⟩
  · change 0 < (1 : ℝ) / 2 + 1 / ((k : ℝ) + 3); positivity
  · have hdiv : 1 / ((k : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    change (1 : ℝ) / 2 + 1 / ((k : ℝ) + 3) < 1; linarith
  · fin_cases i <;> norm_num [sampleSwarmCoeffs]
  · fin_cases i <;> norm_num [sampleSwarmCoeffs]

/-- Negative admissibility witness: inertia `1` violates `HasAdmissibleCoeffs`. -/
theorem not_hasAdmissibleCoeffs_inertia_one :
    ¬ HasAdmissibleCoeffs { sampleSwarmCoeffs with inertia := fun _ ↦ 1 } := by
  intro h; have hlt := h.inertia_lt_one 0; norm_num at hlt

/-- Negative admissibility witness: zero cognitive weight violates `HasAdmissibleCoeffs`. -/
theorem not_hasAdmissibleCoeffs_cognitive_zero :
    ¬ HasAdmissibleCoeffs { sampleSwarmCoeffs with cognitive := 0 } := by
  intro h; have hpos := h.cognitive_pos; norm_num at hpos

/-- Strictly positive harmonic descent sequence `k ↦ 1 + 1 / (k + 1)`. -/
noncomputable def harmonicPlusOne (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)

/-- `PaperLib.ParticleSwarm.harmonicPlusOne` is strictly antitone on `ℕ`. -/
theorem strictAnti_harmonicPlusOne : StrictAnti harmonicPlusOne :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    dsimp [harmonicPlusOne]
    have hlt : (k : ℝ) + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (k : ℝ) + 1) hlt]

/-- Negative termination witness on `PaperLib.ParticleSwarm.harmonicPlusOne`. -/
theorem not_isTerminated_harmonicPlusOne : ¬ IsTerminated 2 5 harmonicPlusOne 3 :=
  not_isTerminated_of_strictAnti strictAnti_harmonicPlusOne (by norm_num) (by norm_num)

/-- Positive horizon-cap termination witness for `PaperLib.ParticleSwarm.harmonicPlusOne` at `k =
5`. -/
theorem isTerminated_harmonicPlusOne_five : IsTerminated 2 5 harmonicPlusOne 5 :=
  isTerminated_self 2 5 harmonicPlusOne

/-- Positive sequence `1 + 1 / (k + 1)` for `k ≤ 1` plateauing at `3 / 2` for `k ≥ 2`. -/
noncomputable def plateauSeq (k : ℕ) : ℝ := if k ≤ 1 then 1 + 1 / ((k : ℝ) + 1) else 3 / 2

/-- Negative witness before stagnation completes: `plateauSeq` is not terminated at `k = 2`. -/
theorem not_isTerminated_plateauSeq_two : ¬ IsTerminated 2 10 plateauSeq 2 := by
  rw [isTerminated_iff]; push Not; refine ⟨by norm_num, fun _ ↦ ?_⟩; norm_num [plateauSeq]

/-- Positive early-stagnation witness below `Kmax`: `plateauSeq` terminates at `k = 3 < 10`. -/
theorem isTerminated_plateauSeq_three : IsTerminated 2 10 plateauSeq 3 :=
  isTerminated_of_stagnation 10 (by norm_num : 2 ≤ 3) (by norm_num [plateauSeq])

/-- Closed unit-shifted square `[1, 2]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (1 : ℝ) 2}

/-- `PaperLib.ParticleSwarm.unitSquareBox` is nonempty. -/
theorem unitSquareBox_nonempty : unitSquareBox.Nonempty :=
  ⟨!₂[1, 1], fun i ↦ by fin_cases i <;> norm_num⟩

/-- `PaperLib.ParticleSwarm.unitSquareBox` is complete. -/
theorem unitSquareBox_isComplete : IsComplete unitSquareBox := by
  have heq : unitSquareBox = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹'
      Set.Icc (1 : ℝ) 2 := by ext x; simp [unitSquareBox]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).isComplete

/-- `PaperLib.ParticleSwarm.unitSquareBox` is convex. -/
theorem unitSquareBox_convex : Convex ℝ unitSquareBox := fun _ hx _ hy _ _ ha hb hab i ↦
  convex_Icc (1 : ℝ) 2 (hx i) (hy i) ha hb hab

private lemma boxClamp_ineq {t y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    (t - max 1 (min 2 t)) * (y - max 1 (min 2 t)) ≤ 0 := by
  rcases le_total t 1 with ht1 | ht1
  · rw [min_eq_right (ht1.trans (by norm_num)), max_eq_left ht1]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht1) (sub_nonneg.mpr hy.1)
  · rcases le_total t 2 with ht2 | ht2
    · rw [min_eq_right ht2, max_eq_right ht1, sub_self, zero_mul]
    · rw [min_eq_left ht2, max_eq_right (by norm_num)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht2) (sub_nonpos.mpr hy.2)

/-- Exact coordinatewise clamping formula for `GameTheory.hilbertProjection` onto
`PaperLib.ParticleSwarm.unitSquareBox`. -/
theorem hilbertProjection_unitSquareBox_eq (z : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.hilbertProjection unitSquareBox unitSquareBox_nonempty
        unitSquareBox_isComplete unitSquareBox_convex z =
      !₂[max 1 (min 2 (z 0)), max 1 (min 2 (z 1))] := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
  · fin_cases i <;> exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h0 := boxClamp_ineq (t := z 0) (hy 0); have h1 := boxClamp_ineq (t := z 1) (hy 1)
    change (y 0 - max 1 (min 2 (z 0))) * (z 0 - max 1 (min 2 (z 0))) +
        (y 1 - max 1 (min 2 (z 1))) * (z 1 - max 1 (min 2 (z 1))) ≤ 0
    linarith

private noncomputable abbrev unitSquareProj :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  GameTheory.hilbertProjection unitSquareBox unitSquareBox_nonempty
    unitSquareBox_isComplete unitSquareBox_convex

/-- Coercive quadratic test objective `x ↦ 1 + ‖x - !₂[2, 2]‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def traceObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + ‖x - (!₂[2, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2

private lemma traceObj_apply (a b : ℝ) :
    traceObj (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = 1 + (a - 2) ^ 2 + (b - 2) ^ 2 := by
  rw [traceObj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring

/-- Constant admissible schedule used in the concrete two-step PSO trace. -/
noncomputable def traceCoeffs : SwarmCoeffs (Fin 2) where
  inertia _ := 1 / 2; cognitive := 1; social := 1
  cogRand _ _ := 1 / 2; socRand _ _ := 1 / 2

/-- Initial particle positions for the concrete two-step PSO trace. -/
noncomputable def traceX0 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 1] | 1 => !₂[5 / 4, 1]

/-- Initial particle velocities for the concrete two-step PSO trace. -/
noncomputable def traceV0 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 1] | 1 => !₂[2, 1]

/-- Global-best value sequence of the concrete two-particle Hilbert-projected PSO trace on
`PaperLib.ParticleSwarm.unitSquareBox`. -/
noncomputable def traceBestVal (k : ℕ) : ℝ :=
  swarmBestVal traceObj
    (GameTheory.hilbertProjection unitSquareBox unitSquareBox_nonempty
      unitSquareBox_isComplete unitSquareBox_convex)
    traceCoeffs traceX0 traceV0 k

private lemma bestParticleIdx_fin2_one_of_lt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : Fin 2 → EuclideanSpace ℝ (Fin 2)} (h : f (P 1) < f (P 0)) :
    bestParticleIdx f P = 1 :=
  bestParticleIdx_eq_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [h.le],
    fun j hj ↦ by obtain rfl : j = 0 := Fin.ext (by omega); exact h⟩

private lemma bestParticleIdx_fin2_zero_of_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : Fin 2 → EuclideanSpace ℝ (Fin 2)} (h : f (P 0) ≤ f (P 1)) :
    bestParticleIdx f P = 0 :=
  bestParticleIdx_eq_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [h],
    fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩

private lemma fin2_lp_eq_iff (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    x = !₂[a, b] ↔ x 0 = a ∧ x 1 = b :=
  ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ by ext j; fin_cases j <;> simp [h0, h1]⟩

private lemma unitSquareBox_step_eq (k : ℕ) (s : SwarmState (Fin 2) (EuclideanSpace ℝ (Fin 2)))
    {v₀ v₁ x₀ x₁ p₀ p₁ g : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : nextVel traceCoeffs k s 0 = v₀) (hv₁ : nextVel traceCoeffs k s 1 = v₁)
    (hx₀ : !₂[max 1 (min 2 (s.pos 0 0 + v₀ 0)), max 1 (min 2 (s.pos 0 1 + v₀ 1))] = x₀)
    (hx₁ : !₂[max 1 (min 2 (s.pos 1 0 + v₁ 0)), max 1 (min 2 (s.pos 1 1 + v₁ 1))] = x₁)
    (hp₀ : nextPBest traceObj x₀ (s.pbest 0) = p₀)
    (hp₁ : nextPBest traceObj x₁ (s.pbest 1) = p₁)
    (hg : nextGBest traceObj (fun i : Fin 2 ↦ if i = 0 then p₀ else p₁) s.gbest = g) :
    swarmStep traceObj unitSquareProj traceCoeffs k s =
      { pos := fun i : Fin 2 ↦ if i = 0 then x₀ else x₁
        vel := fun i : Fin 2 ↦ if i = 0 then v₀ else v₁
        pbest := fun i : Fin 2 ↦ if i = 0 then p₀ else p₁
        gbest := g } := by
  have hx0 : nextPos unitSquareProj traceCoeffs k s 0 = x₀ := by
    rw [nextPos_def, hv₀, unitSquareProj, hilbertProjection_unitSquareBox_eq]; exact hx₀
  have hx1 : nextPos unitSquareProj traceCoeffs k s 1 = x₁ := by
    rw [nextPos_def, hv₁, unitSquareProj, hilbertProjection_unitSquareBox_eq]; exact hx₁
  have hp : (fun i ↦ nextPBest traceObj (nextPos unitSquareProj traceCoeffs k s i) (s.pbest i)) =
      fun i : Fin 2 ↦ if i = 0 then p₀ else p₁ := by
    funext i; fin_cases i <;> simp [hx0, hx1, hp₀, hp₁]
  refine SwarmState.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (funext fun i ↦ ?_) ?_
  · fin_cases i <;> simp [hx0, hx1]
  · fin_cases i
    · exact hv₀
    · exact hv₁
  · simp only [swarmStep_pbest]; exact congrFun hp i
  · rw [swarmStep_gbest, hp]; exact hg

private noncomputable def traceState1 : SwarmState (Fin 2) (EuclideanSpace ℝ (Fin 2)) where
  pos i := if i = 0 then !₂[13 / 8, 3 / 2] else !₂[2, 3 / 2]
  vel i := if i = 0 then !₂[5 / 8, 1 / 2] else !₂[1, 1 / 2]
  pbest i := if i = 0 then !₂[13 / 8, 3 / 2] else !₂[2, 3 / 2]
  gbest := !₂[2, 3 / 2]

private lemma trace_step0_bestIdx : bestParticleIdx traceObj traceX0 = 1 :=
  bestParticleIdx_fin2_one_of_lt (by simp [traceX0, traceObj_apply]; norm_num)

private lemma trace_step1_eq :
    swarmTrajectory traceObj unitSquareProj traceCoeffs traceX0 traceV0 1 = traceState1 := by
  let p1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then !₂[13 / 8, 3 / 2] else !₂[2, 3 / 2]
  have hidx1 : bestParticleIdx traceObj p1 = 1 :=
    bestParticleIdx_fin2_one_of_lt (by simp [p1, traceObj_apply]; norm_num)
  rw [swarmTrajectory_succ, swarmTrajectory_zero]
  refine unitSquareBox_step_eq 0 (swarmInit traceObj traceX0 traceV0)
    (v₀ := !₂[5 / 8, 1 / 2]) (v₁ := !₂[1, 1 / 2])
    (x₀ := !₂[13 / 8, 3 / 2]) (x₁ := !₂[2, 3 / 2])
    (p₀ := !₂[13 / 8, 3 / 2]) (p₁ := !₂[2, 3 / 2]) (g := !₂[2, 3 / 2]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [fin2_lp_eq_iff]; simp [traceCoeffs, traceX0, traceV0, trace_step0_bestIdx]; norm_num
  · rw [fin2_lp_eq_iff]; simp [traceCoeffs, traceX0, traceV0, trace_step0_bestIdx]
  · rw [fin2_lp_eq_iff]; simp [traceX0]; norm_num
  · rw [fin2_lp_eq_iff]; simp [traceX0]; norm_num
  · exact nextPBest_of_lt (by simp [traceX0, traceObj_apply]; norm_num)
  · exact nextPBest_of_lt (by simp [traceX0, traceObj_apply]; norm_num)
  · rw [swarmInit_gbest, trace_step0_bestIdx, nextGBest_of_lt (by
      rw [hidx1]; simp [traceX0, traceObj_apply]; norm_num), hidx1]; rfl

/-- Initial global-best value of the two-step trace: `traceBestVal 0 = 41 / 16`. -/
theorem traceBestVal_step_zero : traceBestVal 0 = 41 / 16 := by
  simp only [traceBestVal, swarmBestVal_apply, swarmTrajectory_zero, swarmInit_gbest,
    trace_step0_bestIdx]
  simp [traceX0, traceObj_apply]; norm_num

/-- Step-1 global-best value of the two-step trace: `traceBestVal 1 = 5 / 4`. -/
theorem traceBestVal_step_one : traceBestVal 1 = 5 / 4 := by
  change swarmBestVal traceObj unitSquareProj traceCoeffs traceX0 traceV0 1 = 5 / 4
  rw [swarmBestVal_apply, trace_step1_eq]; simp [traceState1, traceObj_apply]; norm_num

/-- Step-2 global-best value of the two-step trace: `traceBestVal 2 = 17 / 16`. -/
theorem traceBestVal_step_two : traceBestVal 2 = 17 / 16 := by
  let p2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then !₂[2, 7 / 4] else !₂[2, 7 / 4]
  have hidx2 : bestParticleIdx traceObj p2 = 0 := bestParticleIdx_fin2_zero_of_le (by simp [p2])
  have hstep2 : swarmTrajectory traceObj unitSquareProj traceCoeffs traceX0 traceV0 2 =
      { pos := p2, vel := fun i : Fin 2 ↦ if i = 0 then !₂[1 / 2, 1 / 4] else !₂[1 / 2, 1 / 4],
        pbest := p2, gbest := !₂[2, 7 / 4] } := by
    rw [swarmTrajectory_succ, trace_step1_eq]
    exact unitSquareBox_step_eq 1 traceState1 (v₀ := !₂[1 / 2, 1 / 4]) (v₁ := !₂[1 / 2, 1 / 4])
      (x₀ := !₂[2, 7 / 4]) (x₁ := !₂[2, 7 / 4]) (p₀ := !₂[2, 7 / 4]) (p₁ := !₂[2, 7 / 4])
      (g := !₂[2, 7 / 4])
      (by rw [fin2_lp_eq_iff]; simp [traceCoeffs, traceState1]; norm_num)
      (by rw [fin2_lp_eq_iff]; simp [traceCoeffs, traceState1]; norm_num)
      (by rw [fin2_lp_eq_iff]; simp [traceState1]; norm_num)
      (by rw [fin2_lp_eq_iff]; simp [traceState1]; norm_num)
      (nextPBest_of_lt (by simp [traceState1, traceObj_apply]; norm_num))
      (nextPBest_of_lt (by simp [traceState1, traceObj_apply]; norm_num))
      (by rw [nextGBest_of_lt (by rw [hidx2]; simp [traceState1, traceObj_apply]; norm_num),
          hidx2]; rfl)
  change swarmBestVal traceObj unitSquareProj traceCoeffs traceX0 traceV0 2 = 17 / 16
  rw [swarmBestVal_apply, hstep2]; simp [traceObj_apply]; norm_num

/-- Active two-step strict descent witness: `traceBestVal 2 < traceBestVal 1 < traceBestVal 0`. -/
theorem traceBestVal_strict_descent :
    traceBestVal 2 < traceBestVal 1 ∧ traceBestVal 1 < traceBestVal 0 := by
  rw [traceBestVal_step_zero, traceBestVal_step_one, traceBestVal_step_two]
  constructor <;> norm_num

/-- Nonzero consensus equilibrium witness on `PaperLib.ParticleSwarm.unitSquareBox` at
`!₂[2, 2]`. -/
theorem hilbertSwarmStep_unitSquareBox_eq_self (k : ℕ) :
    let eqState : SwarmState (Fin 2) (EuclideanSpace ℝ (Fin 2)) :=
      { pos := fun _ ↦ !₂[2, 2], vel := fun _ ↦ 0, pbest := fun _ ↦ !₂[2, 2], gbest := !₂[2, 2] }
    hilbertSwarmStep traceObj unitSquareBox unitSquareBox_nonempty
      unitSquareBox_isComplete unitSquareBox_convex traceCoeffs k eqState = eqState := by
  intro eqState
  refine hilbertSwarmStep_eq_self_of_consensus traceObj unitSquareBox_nonempty
    unitSquareBox_isComplete unitSquareBox_convex traceCoeffs k eqState
    (fun i ↦ ?_) (fun _ ↦ ⟨rfl, rfl, rfl⟩)
  fin_cases i <;> simp [eqState]

end SeparationWitnesses

end PaperLib.ParticleSwarm

end
