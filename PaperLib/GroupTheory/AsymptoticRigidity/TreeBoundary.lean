module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeHoweMoore
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Visual Boundary of the Free-Group Cayley Tree (`TreeBoundary`)

Foundations (under standard Lean axioms) for the visual boundary `TreeBoundary X` of `freeCayleyTree
X`, its jointly
continuous faithful `AltTreeGroup X`-action, the Busemann cocycle, the quasi-invariant visual
probability measure `visualMeasure X`, north--south dynamics for `hypShift x₀`, and the
horospherical-plus-shift structure of the end stabilizer `endStab X x₀`.

## Main declarations

- `Group.BurgerMozes.TreeBoundary`: space of infinite reduced geodesic rays from `1` with compact
  second-countable Hausdorff topology and Borel σ-algebra.
- `Group.BurgerMozes.TreeBoundary.ray`, `Group.BurgerMozes.TreeBoundary.cyl`: geodesic ray vertices
  and clopen cylinder sets generating the Borel σ-algebra.
- `Group.BurgerMozes.TreeBoundary.busemann`: locally constant even Busemann cocycle and jointly
  continuous faithful `AltTreeGroup X`-action on `TreeBoundary X`.
- `Group.BurgerMozes.TreeBoundary.visualMeasure`, `Group.BurgerMozes.TreeBoundary.visualJac`:
  visual probability measure and exact Radon--Nikodym derivative under `AltTreeGroup X`.
- `Group.BurgerMozes.TreeBoundary.posEnd`, `Group.BurgerMozes.TreeBoundary.negEnd`,
  `Group.BurgerMozes.TreeBoundary.endStab`, `Group.BurgerMozes.TreeBoundary.endStabCompact`:
  north--south dynamics of `hypShift x₀` and compact exhaustion of the horospherical subgroup.
-/

@[expose] public section

open SimpleGraph Topology Filter

namespace Group.BurgerMozes

/-! ### 1. Geodesic Distance Splitting on `freeCayleyTree X` -/

section TreeDistanceSplit

variable {X : Type*} [DecidableEq X]

lemma norm_parent_iter {u : FreeGroup X} :
    ∀ {k : ℕ}, k ≤ FreeGroup.norm u → FreeGroup.norm (parent^[k] u) = FreeGroup.norm u - k
  | 0, _ => by simp
  | k + 1, hk => by
    have hu : u ≠ 1 := by
      rintro rfl
      rw [FreeGroup.norm_one] at hk
      omega
    have hnp := norm_parent_add_one hu
    rw [Function.iterate_succ_apply]
    have ih := norm_parent_iter (u := parent u) (k := k) (by omega)
    omega

lemma norm_eq_wordDist_add_norm_of_inBranch_parent {w a : FreeGroup X} (hw : w ≠ 1)
    (ha : inBranch (parent w) w a) :
    FreeGroup.norm a = wordDist w a + FreeGroup.norm w := by
  suffices h : ∀ n (a : FreeGroup X), FreeGroup.norm a = n → inBranch (parent w) w a →
      FreeGroup.norm a = wordDist w a + FreeGroup.norm w from h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn hb
    by_cases haw : a = w
    · subst haw; simp [wordDist]
    · have ha1 : a ≠ 1 := by
        rintro rfl
        have hge := inBranch_parent_imp_norm_ge hw hb
        have hnw := norm_parent_add_one hw
        rw [FreeGroup.norm_one] at hge
        omega
      have hpa : inBranch (parent w) w (parent a) := (inBranch_parent_step hw ha1 haw).mp hb
      have hnp := norm_parent_add_one ha1
      have hip := ih (FreeGroup.norm (parent a)) (by omega) (parent a) rfl hpa
      have hdiff := wordDist_adj_diff_one (adj_parent ha1) w
      rw [wordDist_comm a w, wordDist_comm (parent a) w] at hdiff
      have htri : FreeGroup.norm a ≤ FreeGroup.norm w + wordDist w a := by
        have h := wordDist_triangle (1 : FreeGroup X) w a
        simpa [wordDist] using h
      omega

lemma wordDist_eq_of_inBranch {u w a b : FreeGroup X}
    (hadj : (freeCayleyTree X).Adj u w)
    (ha : inBranch u w a) (hb : inBranch w u b) :
    wordDist a b = wordDist w a + 1 + wordDist u b := by
  let u' : FreeGroup X := b⁻¹ * u
  let w' : FreeGroup X := b⁻¹ * w
  let a' : FreeGroup X := b⁻¹ * a
  have hadj' : (freeCayleyTree X).Adj u' w' := (leftTrans b⁻¹).map_rel_iff.mpr hadj
  have ha' : inBranch u' w' a' := (inBranch_mul_left b⁻¹ u w a).mpr ha
  have hb' : inBranch w' u' 1 := by
    have h := (inBranch_mul_left b⁻¹ w u b).mpr hb
    simpa [u', w'] using h
  have hlt : FreeGroup.norm u' < FreeGroup.norm w' := by
    simpa [inBranch_iff, wordDist] using hb'
  have hw'1 : w' ≠ 1 := by
    rintro h
    rw [h, FreeGroup.norm_one] at hlt
    omega
  have hdiff := wordDist_adj_diff_one hadj' (1 : FreeGroup X)
  have hnorm_w' : FreeGroup.norm w' = FreeGroup.norm u' + 1 := by
    have h1 : wordDist u' 1 = FreeGroup.norm u' := by rw [wordDist_comm]; simp [wordDist]
    have h2 : wordDist w' 1 = FreeGroup.norm w' := by rw [wordDist_comm]; simp [wordDist]
    rw [h1, h2] at hdiff
    omega
  have hpu' : parent w' = u' := (parent_unique hadj'.symm (by omega)).symm
  have hsplit := norm_eq_wordDist_add_norm_of_inBranch_parent hw'1 (hpu'.symm ▸ ha')
  have hda : wordDist a b = FreeGroup.norm a' := by
    rw [wordDist_comm]; simp [wordDist, a']
  have hdw : wordDist w a = wordDist w' a' := by
    simp [wordDist, w', a']
  have hdu : wordDist u b = FreeGroup.norm u' := by
    rw [wordDist_comm]; simp [wordDist, u']
  omega

end TreeDistanceSplit

/-! ### 2. The Visual Boundary `TreeBoundary X`, Rays, and Cylinders -/

/-- The visual boundary of `freeCayleyTree X`: infinite reduced sequences of signed edge labels
starting from the root `1`. -/
structure TreeBoundary (X : Type*) where
  /-- Infinite sequence of signed edge labels along the geodesic ray from `1`. -/
  seq : ℕ → X × Bool
  /-- Non-backtracking condition: consecutive letters are never inverses. -/
  reduced : ∀ n : ℕ, seq (n + 1) ≠ invLetter (seq n)

namespace TreeBoundary

section Core

variable {X : Type*}

@[ext] lemma ext {ξ₁ ξ₂ : TreeBoundary X}
    (h : ∀ n, ξ₁.seq n = ξ₂.seq n) : ξ₁ = ξ₂ := by
  cases ξ₁
  cases ξ₂
  congr 1
  exact funext h

lemma seq_injective : Function.Injective (TreeBoundary.seq (X := X)) :=
  fun _ _ h ↦ ext fun n ↦ congrFun h n

/-- Pointwise-convergence topology on `TreeBoundary X`, induced from `ℕ → X × Bool` with the
discrete topology on `X × Bool`. -/
instance instTopologicalSpaceTreeBoundary : TopologicalSpace (TreeBoundary X) :=
  @TopologicalSpace.induced (TreeBoundary X) (ℕ → X × Bool)
    (fun ξ ↦ ξ.seq) (@Pi.topologicalSpace ℕ (fun _ ↦ X × Bool) fun _ ↦ ⊥)

/-- Borel σ-algebra on `TreeBoundary X`. -/
instance instMeasurableSpaceTreeBoundary : MeasurableSpace (TreeBoundary X) :=
  borel (TreeBoundary X)

instance instBorelSpaceTreeBoundary : BorelSpace (TreeBoundary X) := ⟨rfl⟩

lemma isInducing_seq :
    @Topology.IsInducing (TreeBoundary X) (ℕ → X × Bool) _
      (@Pi.topologicalSpace ℕ (fun _ ↦ X × Bool) fun _ ↦ ⊥)
      (fun ξ ↦ ξ.seq) :=
  @Topology.IsInducing.mk (TreeBoundary X) (ℕ → X × Bool) _
    (@Pi.topologicalSpace ℕ (fun _ ↦ X × Bool) fun _ ↦ ⊥)
    (fun ξ ↦ ξ.seq) rfl

private lemma isClosedRangeSeq :
    @IsClosed (ℕ → X × Bool) (@Pi.topologicalSpace ℕ (fun _ ↦ X × Bool) fun _ ↦ ⊥)
      (Set.range (TreeBoundary.seq (X := X))) := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  have hrange : Set.range (TreeBoundary.seq (X := X)) =
      ⋂ n : ℕ, {a : ℕ → X × Bool | a (n + 1) ≠ invLetter (a n)} := by
    ext a
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ξ, hξ⟩ n ↦ hξ ▸ ξ.reduced n, fun h ↦ ⟨⟨a, h⟩, rfl⟩⟩
  rw [hrange]
  refine isClosed_iInter fun n ↦ ?_
  have hcont : Continuous (fun a : ℕ → X × Bool ↦ (a (n + 1), a n)) :=
    (continuous_apply (n + 1)).prodMk (continuous_apply n)
  exact (isClosed_discrete {p : (X × Bool) × (X × Bool) | p.1 ≠ invLetter p.2}).preimage hcont

instance instT2SpaceTreeBoundary : T2Space (TreeBoundary X) := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  have hemb : Topology.IsEmbedding (TreeBoundary.seq (X := X)) :=
    ⟨isInducing_seq, seq_injective⟩
  exact hemb.t2Space

instance instCompactSpaceTreeBoundary [Finite X] : CompactSpace (TreeBoundary X) := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  rw [← isCompact_univ_iff, isInducing_seq.isCompact_iff, Set.image_univ]
  exact isClosedRangeSeq.isCompact

instance instSecondCountableTreeBoundary [Countable X] :
    SecondCountableTopology (TreeBoundary X) := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  exact isInducing_seq.secondCountableTopology

lemma isClopen_seq_eq (n : ℕ) (l : X × Bool) :
    IsClopen {ξ : TreeBoundary X | ξ.seq n = l} := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  have hcont : Continuous (fun ξ : TreeBoundary X ↦ ξ.seq n) :=
    (continuous_apply n).comp isInducing_seq.continuous
  exact ⟨(isClosed_discrete ({l} : Set (X × Bool))).preimage hcont,
    (isOpen_discrete ({l} : Set (X × Bool))).preimage hcont⟩

/-- The `n`-th vertex along the geodesic ray `ξ` starting from `1`. -/
def ray (ξ : TreeBoundary X) : ℕ → FreeGroup X
  | 0 => 1
  | n + 1 => ray ξ n * signedGen (ξ.seq n)

@[simp] lemma ray_zero (ξ : TreeBoundary X) : ray ξ 0 = 1 := rfl

lemma ray_succ (ξ : TreeBoundary X) (n : ℕ) :
    ray ξ (n + 1) = ray ξ n * signedGen (ξ.seq n) := rfl

lemma invLetter_ne_self (l : X × Bool) : invLetter l ≠ l := by
  rcases l with ⟨x, b⟩
  cases b <;> intro h <;> exact Bool.noConfusion (congrArg Prod.snd h)

end Core

section RayGeometry

variable {X : Type*} [DecidableEq X]

lemma toWord_inv_ray_succ (ξ : TreeBoundary X) :
    ∀ n : ℕ, (ray ξ (n + 1))⁻¹.toWord = invLetter (ξ.seq n) :: (ray ξ n)⁻¹.toWord
  | 0 => by
    rw [ray_succ, ray_zero, toWord_inv_mul_signedGen]
    simp
  | n + 1 => by
    have ih := toWord_inv_ray_succ ξ n
    rw [ray_succ, toWord_inv_mul_signedGen, ih]
    have hne : invLetter (ξ.seq n) ≠ ξ.seq (n + 1) := (ξ.reduced n).symm
    simp [hne]

lemma norm_ray (ξ : TreeBoundary X) : ∀ n : ℕ, FreeGroup.norm (ray ξ n) = n
  | 0 => by simp [ray]
  | n + 1 => by
    have ih := norm_ray ξ n
    have hinv : ∀ u : FreeGroup X, FreeGroup.norm u = u⁻¹.toWord.length := fun u ↦ by
      simp [FreeGroup.norm]
    rw [hinv (ray ξ (n + 1)), toWord_inv_ray_succ, List.length_cons, ← hinv (ray ξ n), ih]

omit [DecidableEq X] in
lemma ray_succ_ne_one (ξ : TreeBoundary X) (n : ℕ) : ray ξ (n + 1) ≠ 1 := by
  classical
  intro h
  have hn := norm_ray ξ (n + 1)
  rw [h, FreeGroup.norm_one] at hn
  omega

lemma parentStep_ray_succ (ξ : TreeBoundary X) (n : ℕ) :
    parentStep (ray ξ (n + 1)) (ray_succ_ne_one ξ n) = invLetter (ξ.seq n) :=
  (List.cons.inj ((toWord_inv_parent_cons (ray_succ_ne_one ξ n)).symm.trans
    (toWord_inv_ray_succ ξ n))).1

lemma parent_ray_succ (ξ : TreeBoundary X) (n : ℕ) :
    parent (ray ξ (n + 1)) = ray ξ n := by
  rw [parent_of_ne_one (ray_succ_ne_one ξ n), parentStep_ray_succ, ray_succ, mul_assoc,
    signedGen_invLetter, mul_inv_cancel, mul_one]

lemma parent_iter_ray (ξ : TreeBoundary X) :
    ∀ (k n : ℕ), parent^[k] (ray ξ (n + k)) = ray ξ n
  | 0, _ => rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply, show n + (k + 1) = (n + k) + 1 by omega,
      parent_ray_succ, parent_iter_ray ξ k n]

omit [DecidableEq X] in
lemma adj_ray_succ (ξ : TreeBoundary X) (n : ℕ) :
    (freeCayleyTree X).Adj (ray ξ n) (ray ξ (n + 1)) :=
  (freeCayleyTree_adj_iff _ _).mpr ⟨ξ.seq n, rfl⟩

omit [DecidableEq X] in
lemma ray_eq_iff_seq_eq {ξ₁ ξ₂ : TreeBoundary X} {n : ℕ} :
    ray ξ₁ n = ray ξ₂ n ↔ ∀ k < n, ξ₁.seq k = ξ₂.seq k := by
  classical
  constructor
  · intro h k hk
    have hstep : ray ξ₁ (k + 1) = ray ξ₂ (k + 1) := by
      have h1 := parent_iter_ray ξ₁ (n - (k + 1)) (k + 1)
      have h2 := parent_iter_ray ξ₂ (n - (k + 1)) (k + 1)
      have heq : k + 1 + (n - (k + 1)) = n := by omega
      rw [heq] at h1 h2
      rw [← h1, ← h2, h]
    have hp1 := parentStep_ray_succ ξ₁ k
    have hp2 := parentStep_ray_succ ξ₂ k
    have hps : invLetter (ξ₁.seq k) = invLetter (ξ₂.seq k) := by
      rw [← hp1, ← hp2]
      congr 1
    simpa using congrArg invLetter hps
  · intro h
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [ray_succ, ray_succ, ih (fun k hk ↦ h k (by omega)), h m (by omega)]

omit [DecidableEq X] in
lemma ext_of_ray {ξ₁ ξ₂ : TreeBoundary X}
    (h : ∀ n, ray ξ₁ n = ray ξ₂ n) : ξ₁ = ξ₂ :=
  ext fun k ↦ (ray_eq_iff_seq_eq.mp (h (k + 1))) k (Nat.lt_succ_self k)

lemma wordDist_ray_of_le (ξ : TreeBoundary X) {m n : ℕ} (hmn : m ≤ n) :
    wordDist (ray ξ m) (ray ξ n) = n - m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp [wordDist]
  | succ k ih =>
    have hadj := adj_ray_succ ξ (m + k)
    have htri : wordDist (ray ξ m) (ray ξ (m + k + 1)) ≤ k + 1 := by
      have h1 := wordDist_triangle (ray ξ m) (ray ξ (m + k)) (ray ξ (m + k + 1))
      have h2 := wordDist_eq_one_iff_adj.mpr hadj
      omega
    have hsub : m + (k + 1) - m = k + 1 := by omega
    have hsub0 : m + k - m = k := by omega
    have hlow : m + k + 1 ≤ m + wordDist (ray ξ m) (ray ξ (m + k + 1)) := by
      have h1 := wordDist_triangle (1 : FreeGroup X) (ray ξ m) (ray ξ (m + k + 1))
      have hn1 : wordDist (1 : FreeGroup X) (ray ξ m) = m := by
        simpa [wordDist] using norm_ray ξ m
      have hn2 : wordDist (1 : FreeGroup X) (ray ξ (m + k + 1)) = m + k + 1 := by
        simpa [wordDist] using norm_ray ξ (m + k + 1)
      omega
    rw [show m + (k + 1) = m + k + 1 by omega] at hsub ⊢
    omega

/-- Construct a geodesic ray passing through a given vertex `u : FreeGroup X`, extending past `u`
by repeating the final letter (or `(x₀, true)` if `u = 1`). -/
def rayOfVertex (x₀ : X) (u : FreeGroup X) : TreeBoundary X where
  seq k :=
    if h : k < u.toWord.length then
      u.toWord[k]
    else if hne : u.toWord ≠ [] then
      u.toWord.getLast hne
    else
      (x₀, true)
  reduced n := by
    by_cases h1 : n + 1 < u.toWord.length
    · have h0 : n < u.toWord.length := by omega
      simp only [h1, h0, ↓reduceDIte]
      have hred : u.toWord.IsChain fun a b ↦ a.1 = b.1 → a.2 = b.2 := FreeGroup.isReduced_toWord
      have hrel := List.isChain_iff_getElem.mp hred n h1
      intro heq
      rcases hln : u.toWord[n] with ⟨a, b⟩
      rw [hln] at heq hrel
      rw [heq] at hrel
      have hb : b = !b := hrel rfl
      cases b <;> exact Bool.noConfusion hb
    · by_cases hne : u.toWord ≠ []
      · by_cases h0 : n < u.toWord.length
        · have hnlast : n = u.toWord.length - 1 := by omega
          simp only [h1, h0, ↓reduceDIte]
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          have hget : u.toWord[n] = u.toWord.getLast hne := by
            rw [List.getLast_eq_getElem]
            congr 1
          rw [hget]
          exact (invLetter_ne_self _).symm
        · simp only [h1, h0, ↓reduceDIte]
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          exact (invLetter_ne_self _).symm
      · have h0 : ¬ n < u.toWord.length := by
          have := not_not.mp hne
          simp [this]
        simp only [h1, h0, hne, ↓reduceDIte]
        exact (invLetter_ne_self _).symm

private lemma mk_take_eq_ray (x₀ : X) (u : FreeGroup X) :
    ∀ k ≤ u.toWord.length, ray (rayOfVertex x₀ u) k = FreeGroup.mk (u.toWord.take k)
  | 0, _ => by simp [ray]; rfl
  | k + 1, hk => by
    have ih := mk_take_eq_ray x₀ u k (by omega)
    rw [ray_succ, ih, List.take_succ_eq_append_getElem (by omega)]
    have hseq : (rayOfVertex x₀ u).seq k = u.toWord[k] := by
      simp [rayOfVertex, show k < u.toWord.length by omega]
    rw [hseq, ← FreeGroup.mul_mk]
    congr 1
    rcases u.toWord[k] with ⟨a, b⟩
    cases b <;> rfl

lemma ray_rayOfVertex (x₀ : X) (u : FreeGroup X) :
    ray (rayOfVertex x₀ u) (FreeGroup.norm u) = u := by
  have h := mk_take_eq_ray x₀ u u.toWord.length le_rfl
  rw [List.take_length, FreeGroup.mk_toWord] at h
  exact h

/-- Clopen cylinder set `cyl u = {ξ | ray ξ (norm u) = u}` of rays passing through `u`. -/
def cyl (u : FreeGroup X) : Set (TreeBoundary X) :=
  {ξ | ray ξ (FreeGroup.norm u) = u}

@[simp] lemma mem_cyl_iff {u : FreeGroup X} {ξ : TreeBoundary X} :
    ξ ∈ cyl u ↔ ray ξ (FreeGroup.norm u) = u := Iff.rfl

@[simp] lemma cyl_one : cyl (1 : FreeGroup X) = Set.univ := by
  ext ξ; simp [cyl]

lemma rayOfVertex_mem_cyl (x₀ : X) (u : FreeGroup X) : rayOfVertex x₀ u ∈ cyl u :=
  ray_rayOfVertex x₀ u

lemma cyl_nonempty [Nonempty X] (u : FreeGroup X) : (cyl u).Nonempty :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨rayOfVertex x₀ u, rayOfVertex_mem_cyl x₀ u⟩

lemma isClopen_cyl (u : FreeGroup X) : IsClopen (cyl u) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have heq : cyl u = ⋂ k : Fin (FreeGroup.norm u),
        {ξ : TreeBoundary X | ξ.seq k.1 = (rayOfVertex x₀ u).seq k.1} := by
      ext ξ
      simp only [mem_cyl_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h k
        exact (ray_eq_iff_seq_eq.mp (h.trans (ray_rayOfVertex x₀ u).symm)) k.1 k.2
      · intro h
        exact (ray_eq_iff_seq_eq.mpr fun k hk ↦ h ⟨k, hk⟩).trans (ray_rayOfVertex x₀ u)
    rw [heq]
    exact isClopen_iInter_of_finite fun k ↦ isClopen_seq_eq k.1 _
  · have hu : u = 1 := by
      by_contra h1
      have hlen : 0 < u.toWord.length := by
        have h0 : FreeGroup.norm u ≠ 0 := by rwa [ne_eq, FreeGroup.norm_eq_zero]
        exact Nat.pos_of_ne_zero h0
      exact hne ⟨(u.toWord[0]'hlen).1⟩
    subst hu
    simpa [cyl_one] using isClopen_univ

lemma isOpen_cyl (u : FreeGroup X) : IsOpen (cyl u) := (isClopen_cyl u).isOpen

lemma isClosed_cyl (u : FreeGroup X) : IsClosed (cyl u) := (isClopen_cyl u).isClosed

lemma measurableSet_cyl (u : FreeGroup X) : MeasurableSet (cyl u) :=
  (isOpen_cyl u).measurableSet

lemma cyl_ray_mem (ξ : TreeBoundary X) (n : ℕ) : ξ ∈ cyl (ray ξ n) := by
  simp [cyl, norm_ray]

lemma mem_cyl_ray_iff {ξ η : TreeBoundary X} {n : ℕ} :
    η ∈ cyl (ray ξ n) ↔ ∀ k < n, η.seq k = ξ.seq k := by
  simp only [mem_cyl_iff, norm_ray, ray_eq_iff_seq_eq]

lemma mem_nhds_iff_exists_cyl {ξ : TreeBoundary X} {s : Set (TreeBoundary X)} :
    s ∈ 𝓝 ξ ↔ ∃ n : ℕ, cyl (ray ξ n) ⊆ s := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  constructor
  · intro hs
    rw [isInducing_seq.nhds_eq_comap, Filter.mem_comap] at hs
    rcases hs with ⟨t, ht, hsub⟩
    rw [nhds_pi, Filter.mem_pi'] at ht
    rcases ht with ⟨I, u, hu, hu_sub⟩
    let n : ℕ := I.sup (· + 1)
    refine ⟨n, fun η hη ↦ hsub (hu_sub fun i hi ↦ ?_)⟩
    have hi_lt : i < n := Finset.le_sup (f := fun j : ℕ ↦ j + 1) hi
    have hseq : η.seq i = ξ.seq i := (mem_cyl_ray_iff.mp hη) i hi_lt
    change η.seq i ∈ u i
    rw [hseq]
    exact mem_of_mem_nhds (hu i)
  · rintro ⟨n, hn⟩
    exact Filter.mem_of_superset ((isOpen_cyl (ray ξ n)).mem_nhds (cyl_ray_mem ξ n)) hn

lemma cyl_disjoint_of_norm_eq {u v : FreeGroup X}
    (hn : FreeGroup.norm u = FreeGroup.norm v) (hne : u ≠ v) :
    Disjoint (cyl u) (cyl v) := by
  rw [Set.disjoint_left]
  intro ξ hu hv
  rw [mem_cyl_iff] at hu hv
  rw [hn] at hu
  exact hne (hu.symm.trans hv)

lemma cyl_subset_of_parent_iter {u v : FreeGroup X} {k : ℕ}
    (hk : FreeGroup.norm u + k = FreeGroup.norm v)
    (hp : parent^[k] v = u) :
    cyl v ⊆ cyl u := by
  intro ξ hξ
  rw [mem_cyl_iff] at hξ ⊢
  have h := parent_iter_ray ξ k (FreeGroup.norm u)
  rw [hk, hξ, hp] at h
  exact h.symm

lemma isPiSystem_cyl : IsPiSystem (Set.range (cyl (X := X))) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨ξ, hξu, hξv⟩
  rw [mem_cyl_iff] at hξu hξv
  by_cases hle : FreeGroup.norm u ≤ FreeGroup.norm v
  · have hp : parent^[FreeGroup.norm v - FreeGroup.norm u] v = u := by
      have h := parent_iter_ray ξ (FreeGroup.norm v - FreeGroup.norm u) (FreeGroup.norm u)
      rwa [show FreeGroup.norm u + (FreeGroup.norm v - FreeGroup.norm u) =
        FreeGroup.norm v by omega, hξv, hξu] at h
    have hsub : cyl v ⊆ cyl u := cyl_subset_of_parent_iter (by omega) hp
    rw [Set.inter_eq_right.mpr hsub]
    exact ⟨v, rfl⟩
  · have hp : parent^[FreeGroup.norm u - FreeGroup.norm v] u = v := by
      have h := parent_iter_ray ξ (FreeGroup.norm u - FreeGroup.norm v) (FreeGroup.norm v)
      rwa [show FreeGroup.norm v + (FreeGroup.norm u - FreeGroup.norm v) =
        FreeGroup.norm u by omega, hξu, hξv] at h
    have hsub : cyl u ⊆ cyl v := cyl_subset_of_parent_iter (by omega) hp
    rw [Set.inter_eq_left.mpr hsub]
    exact ⟨u, rfl⟩

lemma iUnion_cyl_sphere [Fintype X] (r : ℕ) :
    (⋃ u ∈ sphere X r, cyl u) = Set.univ := by
  ext ξ
  simp only [Set.mem_iUnion, mem_cyl_iff, mem_sphere_iff, Set.mem_univ, iff_true]
  exact ⟨ray ξ r, norm_ray ξ r, by rw [norm_ray]⟩

lemma cyl_eq_biUnion_sphere [Fintype X] (u : FreeGroup X) {r : ℕ} (hr : FreeGroup.norm u ≤ r) :
    cyl u =
      ⋃ v ∈ (sphere X r).filter (fun v ↦ parent^[r - FreeGroup.norm u] v = u), cyl v := by
  ext ξ
  simp only [Set.mem_iUnion, Finset.mem_filter, mem_sphere_iff, mem_cyl_iff]
  constructor
  · intro hξ
    refine ⟨ray ξ r, ⟨norm_ray ξ r, ?_⟩, by rw [norm_ray]⟩
    have h := parent_iter_ray ξ (r - FreeGroup.norm u) (FreeGroup.norm u)
    rwa [show FreeGroup.norm u + (r - FreeGroup.norm u) = r by omega, hξ] at h
  · rintro ⟨v, ⟨hnv, hp⟩, hξv⟩
    exact cyl_subset_of_parent_iter (by omega) hp hξv

lemma borel_eq_generateFrom_cyl [Countable X] :
    (inferInstance : MeasurableSpace (TreeBoundary X)) =
      MeasurableSpace.generateFrom (Set.range (cyl (X := X))) := by
  have _ : Countable (FreeGroup X) :=
    (Function.LeftInverse.injective (g := FreeGroup.mk)
      (f := FreeGroup.toWord (α := X)) fun _ ↦ FreeGroup.mk_toWord).countable
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    have hcov : s = ⋃ u ∈ {u : FreeGroup X | cyl u ⊆ s}, cyl u := by
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hξ
        obtain ⟨n, hn⟩ := mem_nhds_iff_exists_cyl.mp (hs.mem_nhds hξ)
        exact ⟨ray ξ n, hn, cyl_ray_mem ξ n⟩
      · rintro ⟨u, hu, hξ⟩
        exact hu hξ
    rw [hcov]
    exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨u, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨u, rfl⟩
    exact measurableSet_cyl u

lemma cyl_injective [Fintype X] (hX : 2 ≤ Fintype.card X) :
    Function.Injective (cyl (X := X)) := by
  intro u v huv
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ξ, hξu⟩ := cyl_nonempty u
  have hξv : ξ ∈ cyl v := huv ▸ hξu
  rw [mem_cyl_iff] at hξu hξv
  by_contra hne
  have hnorm_ne : FreeGroup.norm u ≠ FreeGroup.norm v := by
    intro heq
    rw [heq] at hξu
    exact hne (hξu.symm.trans hξv)
  have hexists_diff : ∀ w : FreeGroup X, ∃ η₁ η₂ : TreeBoundary X,
      η₁ ∈ cyl w ∧ η₂ ∈ cyl w ∧
        η₁.seq (FreeGroup.norm w) ≠ η₂.seq (FreeGroup.norm w) := by
    intro w
    have hcard : 3 ≤ Fintype.card (X × Bool) := by
      rw [Fintype.card_prod, Fintype.card_bool]; omega
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let η₀ := rayOfVertex x₀ w
    let forbid : Finset (X × Bool) :=
      if hw : w = 1 then ∅ else {invLetter (η₀.seq (FreeGroup.norm w - 1))}
    have hforb_le : forbid.card ≤ 1 := by
      by_cases hw : w = 1 <;> simp [forbid, hw]
    have hrem : 2 ≤ (Finset.univ \ forbid).card := by
      have hsub : forbid ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨l₁, hl₁, l₂, hl₂, hlne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ forbid).card)
    have mkRay : ∀ l ∈ Finset.univ \ forbid, ∃ η : TreeBoundary X,
        η ∈ cyl w ∧ η.seq (FreeGroup.norm w) = l := fun l hl ↦ by
      refine ⟨⟨fun k ↦ if k < FreeGroup.norm w then η₀.seq k else l,
        fun n ↦ ?_⟩, ?_, by simp⟩
      · by_cases h1 : n + 1 < FreeGroup.norm w
        · have h0 : n < FreeGroup.norm w := by omega
          simp only [h1, h0, ↓reduceIte]
          exact η₀.reduced n
        · by_cases h0 : n < FreeGroup.norm w
          · have hnw : n = FreeGroup.norm w - 1 := by omega
            have hw1 : w ≠ 1 := by
              rintro rfl; rw [FreeGroup.norm_one] at h0; omega
            intro heq
            simp only [h1, h0, ↓reduceIte] at heq
            rw [hnw] at heq
            have hmem : l ∈ forbid := by simp [forbid, hw1, heq]
            exact (Finset.mem_sdiff.mp hl).2 hmem
          · simp only [h1, h0, ↓reduceIte]
            exact (invLetter_ne_self l).symm
      · rw [mem_cyl_iff]
        refine (ray_eq_iff_seq_eq.mpr fun k hk ↦ ?_).trans (ray_rayOfVertex x₀ w)
        simp [η₀, hk]
    obtain ⟨η₁, h1, h1s⟩ := mkRay l₁ hl₁
    obtain ⟨η₂, h2, h2s⟩ := mkRay l₂ hl₂
    exact ⟨η₁, η₂, h1, h2, by rw [h1s, h2s]; exact hlne⟩
  rcases Nat.lt_or_gt_of_ne hnorm_ne with hlt | hlt
  · obtain ⟨η₁, η₂, h1, h2, hdiff⟩ := hexists_diff u
    have h1v : η₁ ∈ cyl v := huv ▸ h1
    have h2v : η₂ ∈ cyl v := huv ▸ h2
    have heq := ray_eq_iff_seq_eq.mp (h1v.trans h2v.symm) (FreeGroup.norm u) hlt
    exact hdiff heq
  · obtain ⟨η₁, η₂, h1, h2, hdiff⟩ := hexists_diff v
    have h1u : η₁ ∈ cyl u := huv.symm ▸ h1
    have h2u : η₂ ∈ cyl u := huv.symm ▸ h2
    have heq := ray_eq_iff_seq_eq.mp (h1u.trans h2u.symm) (FreeGroup.norm v) hlt
    exact hdiff heq

end RayGeometry

/-! ### 3. Jointly Continuous Faithful `AltTreeGroup X`-Action and Busemann Cocycle -/

section ActionAndBusemann

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma norm_map_ray_succ (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    FreeGroup.norm (g (ray ξ (m + 1))) = FreeGroup.norm (g (ray ξ m)) + 1 ∧
      parent (g (ray ξ (m + 1))) = g (ray ξ m) := by
  let u := g (ray ξ m)
  let w := g (ray ξ (m + 1))
  have hadj : (freeCayleyTree X).Adj u w := g.map_adj.mpr (adj_ray_succ ξ m)
  have hdiff := wordDist_adj_diff_one hadj (1 : FreeGroup X)
  have hdu : wordDist u 1 = FreeGroup.norm u := by rw [wordDist_comm]; simp [wordDist]
  have hdw : wordDist w 1 = FreeGroup.norm w := by rw [wordDist_comm]; simp [wordDist]
  rw [hdu, hdw] at hdiff
  have hinc : FreeGroup.norm w = FreeGroup.norm u + 1 := by
    rcases hdiff with h | h
    · exact h
    · exfalso
      have ha : inBranch u w 1 := by
        rw [inBranch_iff, hdw, hdu]; omega
      have hb : inBranch w u (g 1) := by
        rw [inBranch_iff]
        have h1 : wordDist u (g 1) = m := by
          rw [wordDist_comm, g.map_wordDist]; simpa [wordDist] using norm_ray ξ m
        have h2 : wordDist w (g 1) = m + 1 := by
          rw [wordDist_comm, g.map_wordDist]; simpa [wordDist] using norm_ray ξ (m + 1)
        omega
      have hsplit := wordDist_eq_of_inBranch hadj ha hb
      have h1g : wordDist (1 : FreeGroup X) (g 1) = FreeGroup.norm (g 1) := by simp [wordDist]
      have hug : wordDist u (g 1) = m := by
        rw [wordDist_comm, g.map_wordDist]; simpa [wordDist] using norm_ray ξ m
      omega
  exact ⟨hinc, (parent_unique hadj.symm (by omega)).symm⟩

lemma norm_map_ray_add (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    ∀ k : ℕ, FreeGroup.norm (g (ray ξ (m + k))) = FreeGroup.norm (g (ray ξ m)) + k
  | 0 => by simp
  | k + 1 => by
    have ih := norm_map_ray_add g ξ hm k
    have hstep := (norm_map_ray_succ g ξ (m := m + k) (by omega)).1
    rw [show m + (k + 1) = m + k + 1 by omega, hstep, ih]
    omega

lemma parent_iter_map_ray (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    ∀ k : ℕ, parent^[k] (g (ray ξ (m + k))) = g (ray ξ m)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show m + (k + 1) = m + k + 1 by omega,
      (norm_map_ray_succ g ξ (m := m + k) (by omega)).2, parent_iter_map_ray g ξ hm k]

/-- The Busemann cocycle `busemann g ξ = norm (g (ray ξ m)) - m` for any `m ≥ norm (g 1)`. -/
def busemann (g : AltTreeGroup X) (ξ : TreeBoundary X) : ℤ :=
  (FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1)))) : ℤ) - (FreeGroup.norm (g 1) : ℤ)

lemma busemann_eq_sub (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    busemann g ξ = (FreeGroup.norm (g (ray ξ m)) : ℤ) - (m : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [busemann, norm_map_ray_add g ξ le_rfl k]
  omega

lemma norm_map_ray_ge_sub (g : AltTreeGroup X) (ξ : TreeBoundary X) (m : ℕ) :
    m ≤ FreeGroup.norm (g (ray ξ m)) + FreeGroup.norm (g 1) := by
  have htri := wordDist_triangle (g 1) (1 : FreeGroup X) (g (ray ξ m))
  have h1 : wordDist (g 1) (g (ray ξ m)) = m := by
    rw [g.map_wordDist]; simpa [wordDist] using norm_ray ξ m
  have h2 : wordDist (g 1) 1 = FreeGroup.norm (g 1) := by
    rw [wordDist_comm]; simp [wordDist]
  have h3 : wordDist (1 : FreeGroup X) (g (ray ξ m)) = FreeGroup.norm (g (ray ξ m)) := by
    simp [wordDist]
  omega

lemma norm_map_ray_le_add (g : AltTreeGroup X) (ξ : TreeBoundary X) (m : ℕ) :
    FreeGroup.norm (g (ray ξ m)) ≤ m + FreeGroup.norm (g 1) := by
  have htri := wordDist_triangle (1 : FreeGroup X) (g 1) (g (ray ξ m))
  have h1 : wordDist (1 : FreeGroup X) (g (ray ξ m)) = FreeGroup.norm (g (ray ξ m)) := by
    simp [wordDist]
  have h2 : wordDist (1 : FreeGroup X) (g 1) = FreeGroup.norm (g 1) := by simp [wordDist]
  have h3 : wordDist (g 1) (g (ray ξ m)) = m := by
    rw [g.map_wordDist]; simpa [wordDist] using norm_ray ξ m
  omega

lemma abs_busemann_le (g : AltTreeGroup X) (ξ : TreeBoundary X) :
    |busemann g ξ| ≤ (FreeGroup.norm (g 1) : ℤ) := by
  have hlow := norm_map_ray_ge_sub g ξ (FreeGroup.norm (g 1))
  have hhi := norm_map_ray_le_add g ξ (FreeGroup.norm (g 1))
  rw [busemann, abs_le]
  omega

lemma even_busemann (g : AltTreeGroup X) (ξ : TreeBoundary X) :
    Even (busemann g ξ) := by
  let v := ray ξ (FreeGroup.norm (g 1))
  have hpar := g.preserves_parity v
  have hiff : Even (FreeGroup.norm (g v)) ↔ Even (FreeGroup.norm v) := by
    rw [← freeGroupParity_eq_one_iff_even_norm, ← freeGroupParity_eq_one_iff_even_norm, hpar]
  rw [norm_ray] at hiff
  rw [busemann]
  by_cases h : Even (FreeGroup.norm (g 1))
  · rcases h with ⟨a, ha⟩
    rcases hiff.mpr ⟨a, ha⟩ with ⟨b, hb⟩
    dsimp only [v] at hb
    exact ⟨(b : ℤ) - (a : ℤ), by omega⟩
  · have h1 : Odd (FreeGroup.norm (g 1)) := Nat.not_even_iff_odd.mp h
    have h2 : Odd (FreeGroup.norm (g v)) := Nat.not_even_iff_odd.mp (mt hiff.mp h)
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    dsimp only [v] at hb
    exact ⟨(b : ℤ) - (a : ℤ), by omega⟩

lemma busemann_one (ξ : TreeBoundary X) : busemann (1 : AltTreeGroup X) ξ = 0 := by
  simp [busemann]

lemma busemann_eq_zero_of_mem_ballStab_zero {g : AltTreeGroup X}
    (hg : g ∈ AltTreeGroup.ballStab X 0) (ξ : TreeBoundary X) :
    busemann g ξ = 0 := by
  have h1 : g 1 = 1 := AltTreeGroup.mem_ballStab_zero_iff.mp hg
  simp [busemann, h1]

/-- The `k`-th vertex along the image ray `g • ξ`. -/
def imgRay (g : AltTreeGroup X) (ξ : TreeBoundary X) (k : ℕ) : FreeGroup X :=
  parent^[FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) - k]
    (g (ray ξ (FreeGroup.norm (g 1) + k)))

lemma imgRay_eq_of_le (g : AltTreeGroup X) (ξ : TreeBoundary X) {k m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) (hkm : k ≤ FreeGroup.norm (g (ray ξ m))) :
    imgRay g ξ k = parent^[FreeGroup.norm (g (ray ξ m)) - k] (g (ray ξ m)) := by
  have hstep : ∀ {m₁ m₂ : ℕ}, FreeGroup.norm (g 1) ≤ m₁ → m₁ ≤ m₂ →
      k ≤ FreeGroup.norm (g (ray ξ m₁)) →
      parent^[FreeGroup.norm (g (ray ξ m₂)) - k] (g (ray ξ m₂)) =
        parent^[FreeGroup.norm (g (ray ξ m₁)) - k] (g (ray ξ m₁)) := by
    intro m₁ m₂ hm₁ hle hk₁
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [norm_map_ray_add g ξ hm₁ d,
      show FreeGroup.norm (g (ray ξ m₁)) + d - k =
        (FreeGroup.norm (g (ray ξ m₁)) - k) + d by omega,
      Function.iterate_add_apply, parent_iter_map_ray g ξ hm₁ d]
  have hk0 : k ≤ FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) := by
    have := norm_map_ray_ge_sub g ξ (FreeGroup.norm (g 1) + k); omega
  unfold imgRay
  by_cases hle : FreeGroup.norm (g 1) + k ≤ m
  · exact (hstep (by omega) hle hk0).symm
  · exact hstep hm (by omega) hkm

lemma norm_imgRay (g : AltTreeGroup X) (ξ : TreeBoundary X) (k : ℕ) :
    FreeGroup.norm (imgRay g ξ k) = k := by
  have hk0 : k ≤ FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) := by
    have := norm_map_ray_ge_sub g ξ (FreeGroup.norm (g 1) + k); omega
  unfold imgRay
  rw [norm_parent_iter (by omega)]
  omega

lemma imgRay_zero (g : AltTreeGroup X) (ξ : TreeBoundary X) : imgRay g ξ 0 = 1 :=
  FreeGroup.norm_eq_zero.mp (norm_imgRay g ξ 0)

lemma imgRay_succ_ne_one (g : AltTreeGroup X) (ξ : TreeBoundary X) (k : ℕ) :
    imgRay g ξ (k + 1) ≠ 1 := by
  intro h
  have hn := norm_imgRay g ξ (k + 1)
  rw [h, FreeGroup.norm_one] at hn
  omega

lemma parent_imgRay_succ (g : AltTreeGroup X) (ξ : TreeBoundary X) (k : ℕ) :
    parent (imgRay g ξ (k + 1)) = imgRay g ξ k := by
  let m := FreeGroup.norm (g 1) + (k + 1)
  have hm : FreeGroup.norm (g 1) ≤ m := by omega
  have hkm : k + 1 ≤ FreeGroup.norm (g (ray ξ m)) := by
    have := norm_map_ray_ge_sub g ξ m; omega
  rw [imgRay_eq_of_le g ξ hm hkm, imgRay_eq_of_le g ξ hm (by omega)]
  rw [show FreeGroup.norm (g (ray ξ m)) - k =
    (FreeGroup.norm (g (ray ξ m)) - (k + 1)) + 1 by omega, Function.iterate_succ_apply']

lemma imgRay_eq_map_ray (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    imgRay g ξ (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m) := by
  rw [imgRay_eq_of_le g ξ hm le_rfl, Nat.sub_self, Function.iterate_zero_apply]

/-- Action of `g : AltTreeGroup X` on a boundary ray `ξ : TreeBoundary X`. -/
def smulBoundary (g : AltTreeGroup X) (ξ : TreeBoundary X) : TreeBoundary X where
  seq k := invLetter (parentStep (imgRay g ξ (k + 1)) (imgRay_succ_ne_one g ξ k))
  reduced n := by
    intro heq
    have hinv : parentStep (imgRay g ξ (n + 2)) (imgRay_succ_ne_one g ξ (n + 1)) =
        invLetter (parentStep (imgRay g ξ (n + 1)) (imgRay_succ_ne_one g ξ n)) := by
      simpa using congrArg invLetter heq
    have hmul := parent_mul_inv_parentStep (imgRay_succ_ne_one g ξ (n + 1))
    rw [parent_imgRay_succ, hinv, invLetter_invLetter] at hmul
    have hpar := parent_of_ne_one (imgRay_succ_ne_one g ξ n)
    rw [← hpar] at hmul
    have hnorm := norm_imgRay g ξ (n + 2)
    rw [← hmul, parent_imgRay_succ, norm_imgRay] at hnorm
    omega

lemma ray_smulBoundary (g : AltTreeGroup X) (ξ : TreeBoundary X) :
    ∀ k : ℕ, ray (smulBoundary g ξ) k = imgRay g ξ k
  | 0 => by rw [ray_zero, imgRay_zero]
  | k + 1 => by
    rw [ray_succ, ray_smulBoundary g ξ k, ← parent_imgRay_succ g ξ k]
    exact parent_mul_inv_parentStep (imgRay_succ_ne_one g ξ k)

lemma ray_smulBoundary_map_ray (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    ray (smulBoundary g ξ) (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m) := by
  rw [ray_smulBoundary, imgRay_eq_map_ray g ξ hm]

lemma eq_smulBoundary_of_eventually {g : AltTreeGroup X} {ξ η : TreeBoundary X} {M : ℕ}
    (hM : ∀ m ≥ M, ray η (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m)) :
    η = smulBoundary g ξ := by
  apply ext_of_ray
  intro k
  let m := max M (FreeGroup.norm (g 1)) + FreeGroup.norm (g 1) + k
  have hmM : M ≤ m := by omega
  have hmD : FreeGroup.norm (g 1) ≤ m := by omega
  have hkm : k ≤ FreeGroup.norm (g (ray ξ m)) := by
    have := norm_map_ray_ge_sub g ξ m; omega
  rw [ray_smulBoundary, imgRay_eq_of_le g ξ hmD hkm, ← hM m hmM, norm_ray]
  have h := parent_iter_ray η (FreeGroup.norm (g (ray ξ m)) - k) k
  rw [show k + (FreeGroup.norm (g (ray ξ m)) - k) = FreeGroup.norm (g (ray ξ m)) by omega] at h
  exact h.symm

instance instMulActionTreeBoundary : MulAction (AltTreeGroup X) (TreeBoundary X) where
  smul := smulBoundary
  one_smul ξ := by
    apply ext_of_ray
    intro k
    change ray (smulBoundary 1 ξ) k = ray ξ k
    rw [ray_smulBoundary]
    have h := imgRay_eq_map_ray (1 : AltTreeGroup X) ξ (m := k) (by simp)
    simpa [norm_ray] using h
  mul_smul g₁ g₂ ξ := by
    symm
    refine eq_smulBoundary_of_eventually (M := FreeGroup.norm (g₁ 1) + FreeGroup.norm (g₂ 1) +
      FreeGroup.norm ((g₁ * g₂) 1)) fun m hm ↦ ?_
    have hm₂ : FreeGroup.norm (g₂ 1) ≤ m := by omega
    let n := FreeGroup.norm (g₂ (ray ξ m))
    have hn₁ : FreeGroup.norm (g₁ 1) ≤ n := by
      have := norm_map_ray_ge_sub g₂ ξ m; omega
    have h2 : ray (smulBoundary g₂ ξ) n = g₂ (ray ξ m) :=
      ray_smulBoundary_map_ray g₂ ξ hm₂
    have h1 := ray_smulBoundary_map_ray g₁ (smulBoundary g₂ ξ) hn₁
    rw [h2] at h1
    exact h1

lemma smul_def (g : AltTreeGroup X) (ξ : TreeBoundary X) : g • ξ = smulBoundary g ξ := rfl

lemma ray_smul_eq_imgRay (g : AltTreeGroup X) (ξ : TreeBoundary X) (k : ℕ) :
    ray (g • ξ) k = imgRay g ξ k := ray_smulBoundary g ξ k

lemma ray_smul_map_ray (g : AltTreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    ray (g • ξ) (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m) :=
  ray_smulBoundary_map_ray g ξ hm

lemma eq_smul_of_eventually {g : AltTreeGroup X} {ξ η : TreeBoundary X} {M : ℕ}
    (hM : ∀ m ≥ M, ray η (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m)) :
    η = g • ξ := eq_smulBoundary_of_eventually hM

lemma busemann_mul (g₁ g₂ : AltTreeGroup X) (ξ : TreeBoundary X) :
    busemann (g₁ * g₂) ξ = busemann g₁ (g₂ • ξ) + busemann g₂ ξ := by
  let m := FreeGroup.norm (g₁ 1) + FreeGroup.norm (g₂ 1) + FreeGroup.norm ((g₁ * g₂) 1)
  have hm₂ : FreeGroup.norm (g₂ 1) ≤ m := by omega
  have hm₁₂ : FreeGroup.norm ((g₁ * g₂) 1) ≤ m := by omega
  let n := FreeGroup.norm (g₂ (ray ξ m))
  have hn₁ : FreeGroup.norm (g₁ 1) ≤ n := by
    have := norm_map_ray_ge_sub g₂ ξ m; omega
  rw [busemann_eq_sub (g₁ * g₂) ξ hm₁₂, busemann_eq_sub g₂ ξ hm₂,
    busemann_eq_sub g₁ (g₂ • ξ) hn₁]
  have h2 : ray (g₂ • ξ) n = g₂ (ray ξ m) := ray_smul_map_ray g₂ ξ hm₂
  rw [h2]
  change ((FreeGroup.norm (g₁ (g₂ (ray ξ m))) : ℤ) - m) =
    ((FreeGroup.norm (g₁ (g₂ (ray ξ m))) : ℤ) - n) + ((n : ℤ) - m)
  omega

lemma busemann_inv (g : AltTreeGroup X) (ξ : TreeBoundary X) :
    busemann g⁻¹ (g • ξ) = -busemann g ξ := by
  have h := busemann_mul g⁻¹ g ξ
  rw [inv_mul_cancel, busemann_one] at h
  omega

lemma isLocallyConstant_busemann :
    IsLocallyConstant (fun p : AltTreeGroup X × TreeBoundary X ↦ busemann p.1 p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g₀, ξ₀⟩
  let D := FreeGroup.norm (g₀ 1)
  let U : Set (AltTreeGroup X) :=
    {g | g 1 = g₀ 1} ∩ {g | g (ray ξ₀ D) = g₀ (ray ξ₀ D)}
  have hU_open : IsOpen U :=
    (AltTreeGroup.isOpen_eval_eq 1 (g₀ 1)).inter
      (AltTreeGroup.isOpen_eval_eq (ray ξ₀ D) (g₀ (ray ξ₀ D)))
  have hU_mem : g₀ ∈ U := ⟨rfl, rfl⟩
  have hV_open : IsOpen (cyl (ray ξ₀ D)) := isOpen_cyl _
  have hV_mem : ξ₀ ∈ cyl (ray ξ₀ D) := cyl_ray_mem ξ₀ D
  refine Filter.mem_of_superset ((hU_open.prod hV_open).mem_nhds ⟨hU_mem, hV_mem⟩) ?_
  rintro ⟨g, ξ⟩ ⟨⟨hg1, hgv⟩, hξ⟩
  have hD : FreeGroup.norm (g 1) = D := congrArg FreeGroup.norm hg1
  have hray : ray ξ D = ray ξ₀ D := by
    rw [mem_cyl_iff, norm_ray] at hξ
    exact hξ
  change busemann g ξ = busemann g₀ ξ₀
  unfold busemann
  rw [hD, hray, hgv]

instance instContinuousSMulTreeBoundary : ContinuousSMul (AltTreeGroup X) (TreeBoundary X) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, ξ₀⟩
    rw [ContinuousAt, Filter.tendsto_def]
    intro s hs
    obtain ⟨k, hk⟩ := mem_nhds_iff_exists_cyl.mp hs
    let m := FreeGroup.norm (g₀ 1) + k
    let U : Set (AltTreeGroup X) :=
      {g | g 1 = g₀ 1} ∩ {g | g (ray ξ₀ m) = g₀ (ray ξ₀ m)}
    have hU_open : IsOpen U :=
      (AltTreeGroup.isOpen_eval_eq 1 (g₀ 1)).inter
        (AltTreeGroup.isOpen_eval_eq (ray ξ₀ m) (g₀ (ray ξ₀ m)))
    refine Filter.mem_of_superset
      ((hU_open.prod (isOpen_cyl (ray ξ₀ m))).mem_nhds
        ⟨⟨rfl, rfl⟩, cyl_ray_mem ξ₀ m⟩) ?_
    rintro ⟨g, ξ⟩ ⟨⟨hg1, hgv⟩, hξ⟩
    apply hk
    rw [mem_cyl_iff, norm_ray, ray_smul_eq_imgRay, ray_smul_eq_imgRay]
    have hD : FreeGroup.norm (g 1) = FreeGroup.norm (g₀ 1) := congrArg FreeGroup.norm hg1
    have hray : ray ξ m = ray ξ₀ m := by
      rw [mem_cyl_iff, norm_ray] at hξ
      exact hξ
    unfold imgRay
    rw [hD, show FreeGroup.norm (g₀ 1) + k = m from rfl, hray, hgv]

lemma smul_mem_cyl_of_le (g : AltTreeGroup X) {u : FreeGroup X}
    (hu : FreeGroup.norm (g 1) ≤ FreeGroup.norm u) {ξ : TreeBoundary X} (hξ : ξ ∈ cyl u) :
    g • ξ ∈ cyl (g u) := by
  rw [mem_cyl_iff] at hξ ⊢
  have h := ray_smul_map_ray g ξ hu
  rwa [hξ] at h

lemma norm_inv_one (g : AltTreeGroup X) : FreeGroup.norm (g⁻¹ 1) = FreeGroup.norm (g 1) := by
  have h : wordDist (1 : FreeGroup X) (g⁻¹ 1) = wordDist (g 1) 1 := by
    have := g.map_wordDist 1 (g⁻¹ 1)
    rw [g.apply_inv_apply] at this
    exact this.symm
  rw [wordDist_comm (g 1) 1] at h
  simpa [wordDist] using h

lemma smul_preimage_cyl_eq (g : AltTreeGroup X) {u : FreeGroup X}
    (hu : 2 * FreeGroup.norm (g 1) ≤ FreeGroup.norm u) :
    (fun ξ : TreeBoundary X ↦ g • ξ) ⁻¹' cyl (g u) = cyl u := by
  ext ξ
  simp only [Set.mem_preimage]
  constructor
  · intro hη
    have hnorm_gu : FreeGroup.norm (g⁻¹ 1) ≤ FreeGroup.norm (g u) := by
      have htri := wordDist_triangle (g 1) (1 : FreeGroup X) (g u)
      have h1 : wordDist (g 1) (g u) = FreeGroup.norm u := by
        rw [g.map_wordDist]; simp [wordDist]
      have h2 : wordDist (g 1) 1 = FreeGroup.norm (g 1) := by
        rw [wordDist_comm]; simp [wordDist]
      have h3 : wordDist (1 : FreeGroup X) (g u) = FreeGroup.norm (g u) := by simp [wordDist]
      rw [norm_inv_one]
      omega
    have hback := smul_mem_cyl_of_le g⁻¹ hnorm_gu hη
    rwa [inv_smul_smul, g.inv_apply_apply] at hback
  · exact smul_mem_cyl_of_le g (by omega)

lemma smul_image_cyl_eq (g : AltTreeGroup X) {u : FreeGroup X}
    (hu : 2 * FreeGroup.norm (g 1) ≤ FreeGroup.norm u) :
    (fun ξ : TreeBoundary X ↦ g • ξ) '' cyl u = cyl (g u) := by
  rw [← smul_preimage_cyl_eq g hu, Set.image_preimage_eq]
  intro η
  exact ⟨g⁻¹ • η, smul_inv_smul g η⟩

lemma smul_image_cyl_of_ballStab_zero {k : AltTreeGroup X}
    (hk : k ∈ AltTreeGroup.ballStab X 0) (u : FreeGroup X) :
    (fun ξ : TreeBoundary X ↦ k • ξ) '' cyl u = cyl (k u) := by
  apply smul_image_cyl_eq
  have h1 : k 1 = 1 := AltTreeGroup.mem_ballStab_zero_iff.mp hk
  simp [h1]

lemma smul_preimage_cyl_of_ballStab_zero {k : AltTreeGroup X}
    (hk : k ∈ AltTreeGroup.ballStab X 0) (u : FreeGroup X) :
    (fun ξ : TreeBoundary X ↦ k • ξ) ⁻¹' cyl (k u) = cyl u := by
  apply smul_preimage_cyl_eq
  have h1 : k 1 = 1 := AltTreeGroup.mem_ballStab_zero_iff.mp hk
  simp [h1]

lemma smul_faithful (hX : 2 ≤ Fintype.card X) {g : AltTreeGroup X}
    (hg : ∀ ξ : TreeBoundary X, g • ξ = ξ) : g = 1 := by
  let R := 2 * FreeGroup.norm (g 1) + 1
  have hfix_ge : ∀ u : FreeGroup X, R ≤ FreeGroup.norm u → g u = u := fun u hu ↦ by
    have himg := smul_image_cyl_eq g (u := u) (by omega)
    have hid : (fun ξ : TreeBoundary X ↦ g • ξ) '' cyl u = cyl u := by
      simp [hg]
    exact cyl_injective hX (himg.symm.trans hid)
  have hfix_down : ∀ d : ℕ, ∀ u : FreeGroup X, R - d ≤ FreeGroup.norm u → g u = u := by
    intro d
    induction d with
    | zero => simpa using hfix_ge
    | succ k ih =>
      intro u hu
      by_cases hge : R - k ≤ FreeGroup.norm u
      · exact ih u hge
      · have hnorm_u : FreeGroup.norm u = R - (k + 1) := by omega
        have hchild : ∃ w₁ w₂ : FreeGroup X, w₁ ≠ w₂ ∧
            (freeCayleyTree X).Adj u w₁ ∧ (freeCayleyTree X).Adj u w₂ ∧
            FreeGroup.norm w₁ = FreeGroup.norm u + 1 ∧
            FreeGroup.norm w₂ = FreeGroup.norm u + 1 := by
          let forbid : Finset (X × Bool) :=
            if hu1 : u = 1 then ∅ else {parentStep u hu1}
          have hcard : 2 ≤ (Finset.univ \ forbid).card := by
            have hf : forbid.card ≤ 1 := by by_cases hu1 : u = 1 <;> simp [forbid, hu1]
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Fintype.card_prod, Fintype.card_bool]
            omega
          obtain ⟨l₁, hl₁, l₂, hl₂, hlne⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ forbid).card)
          have hnorm_step : ∀ l ∈ Finset.univ \ forbid,
              FreeGroup.norm (u * signedGen l) = FreeGroup.norm u + 1 := fun l hl ↦ by
            by_cases hu1 : u = 1
            · subst hu1
              rw [one_mul, FreeGroup.norm_one, zero_add]
              change (signedGen l).toWord.length = 1
              rw [signedGen_toWord]; rfl
            · apply norm_mul_signedGen_of_ne_parentStep hu1
              intro heq
              exact (Finset.mem_sdiff.mp hl).2 (by simp [forbid, hu1, heq])
          refine ⟨u * signedGen l₁, u * signedGen l₂, ?_,
            (freeCayleyTree_adj_iff _ _).mpr ⟨l₁, rfl⟩,
            (freeCayleyTree_adj_iff _ _).mpr ⟨l₂, rfl⟩,
            hnorm_step l₁ hl₁, hnorm_step l₂ hl₂⟩
          intro heq
          exact hlne (signedGen_injective (mul_left_cancel heq))
        obtain ⟨w₁, w₂, hwne, ha1, ha2, hn1, hn2⟩ := hchild
        have hgw1 : g w₁ = w₁ := ih w₁ (by omega)
        have hgw2 : g w₂ = w₂ := ih w₂ (by omega)
        have hga1 : (freeCayleyTree X).Adj (g u) w₁ := hgw1 ▸ g.map_adj.mpr ha1
        have hga2 : (freeCayleyTree X).Adj (g u) w₂ := hgw2 ▸ g.map_adj.mpr ha2
        by_contra hne
        have hd2 : wordDist u (g u) ≠ 0 := by
          intro h0
          have hinv : u⁻¹ * g u = 1 := FreeGroup.norm_eq_zero.mp h0
          exact hne (inv_mul_eq_one.mp hinv).symm
        have hd3 : wordDist u (g u) ≠ 1 := by
          intro h1
          have hadju : (freeCayleyTree X).Adj u (g u) := wordDist_eq_one_iff_adj.mp h1
          have hp1 := g.preserves_parity u
          rcases (freeCayleyTree_adj_iff u (g u)).mp hadju with ⟨l, hl⟩
          rw [hl, map_mul, freeGroupParity_signedGen] at hp1
          simp at hp1
        have hin1 : inBranch u w₁ (g u) := by
          rw [inBranch_iff]
          have hd1 : wordDist w₁ (g u) = 1 := wordDist_eq_one_iff_adj.mpr hga1.symm
          omega
        have hin2 : inBranch u w₂ (g u) := by
          rw [inBranch_iff]
          have hd1 : wordDist w₂ (g u) = 1 := wordDist_eq_one_iff_adj.mpr hga2.symm
          omega
        exact inBranch_disjoint ha1 ha2 hwne ⟨hin1, hin2⟩
  exact AltTreeGroup.ext fun u ↦ hfix_down R u (by omega)

end ActionAndBusemann


end TreeBoundary

end Group.BurgerMozes
