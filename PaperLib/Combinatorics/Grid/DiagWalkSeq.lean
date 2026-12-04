module

public import PaperLib.Combinatorics.Grid.IsometricPathCover

/-!
# Diagonal Walk Sequences and Single-Family Expansion for Square Grids

This module develops the row-reversal automorphism on `Combinatorics.Grid.rectGridGraph`,
corner-to-corner monotone walk extensions, the diagonal-coordinate representation
`Combinatorics.Grid.DiagWalkSeq`, two-sweep separation preserving covered grid cells, and the
single-family union cardinality bound `Combinatorics.Grid.card_biUnion_diagSupport_le`.

## Main declarations

- `Combinatorics.Grid.rectGridRowRevIso`, `Combinatorics.Grid.isMonotonePPWalk_map_rowRev_iff`,
  `Combinatorics.Grid.isMonotonePMWalk_map_rowRev_iff`: row-reversal automorphism of
  `Combinatorics.Grid.rectGridGraph` and its exchange between $(+, +)$- and $(+, -)$-monotone
  walks.
- `Combinatorics.Grid.IsMonotonePPWalk.exists_full_extension`,
  `Combinatorics.Grid.IsMonotonePMWalk.exists_full_extension`: corner-to-corner monotone walk
  extensions on nonempty square grids.
- `Combinatorics.Grid.diagBound`, `Combinatorics.Grid.IsStepParityFn`,
  `Combinatorics.Grid.DiagWalkSeq`, `Combinatorics.Grid.diagSupport`,
  `Combinatorics.Grid.middleBand`, `Combinatorics.Grid.expandPPFamily`,
  `Combinatorics.Grid.card_biUnion_diagSupport_le`: diagonal-coordinate representation, two-sweep
  separation preserving covered vertices, and the single-family union bound.
-/

@[expose] public section

namespace Combinatorics.Grid

section RowReversalAndExtensions

/-- Row-reversal automorphism $(r, c) \mapsto (\mathrm{Fin.rev}\,r, c)$ of
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
def rectGridRowRevIso (m n : ℕ) : rectGridGraph m n ≃g rectGridGraph m n where
  toEquiv := Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))
  map_rel_iff' {u v} := by
    rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Fin.revPerm_apply,
      rectGridGraph_adj, rectGridDist_def]
    have h1 : ((Fin.rev u₁ : ℕ) : ℤ) = (m : ℤ) - 1 - u₁ := by simp [Fin.val_rev]; omega
    have h2 : ((Fin.rev v₁ : ℕ) : ℤ) = (m : ℤ) - 1 - v₁ := by simp [Fin.val_rev]; omega
    rw [h1, h2]; omega

/-- The underlying equivalence of `Combinatorics.Grid.rectGridRowRevIso`. -/
lemma rectGridRowRevIso_def (m n : ℕ) :
    (rectGridRowRevIso m n).toEquiv = Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n)) := rfl

/-- Evaluation of `Combinatorics.Grid.rectGridRowRevIso`. -/
@[simp, grind =] lemma rectGridRowRevIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridRowRevIso m n u = (Fin.rev u.1, u.2) := rfl

/-- Inverse evaluation of `Combinatorics.Grid.rectGridRowRevIso`. -/
@[grind =] lemma rectGridRowRevIso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridRowRevIso m n).symm u = (Fin.rev u.1, u.2) := by
  rw [(rectGridRowRevIso m n).symm_apply_eq]; ext <;> simp

/-- `Combinatorics.Grid.rectGridRowRevIso` is an involution. -/
@[simp] lemma rectGridRowRevIso_symm (m n : ℕ) :
    (rectGridRowRevIso m n).symm = rectGridRowRevIso m n := by
  ext u <;> simp [rectGridRowRevIso_symm_apply]

private lemma isUpStep_rowRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsUpStep (rectGridRowRevIso m n u) (rectGridRowRevIso m n v) ↔ IsDownStep u v := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  simp only [rectGridRowRevIso_apply, isUpStep_iff, isDownStep_iff, Fin.val_rev]; omega

private lemma isDownStep_rowRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsDownStep (rectGridRowRevIso m n u) (rectGridRowRevIso m n v) ↔ IsUpStep u v := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  simp only [rectGridRowRevIso_apply, isDownStep_iff, isUpStep_iff, Fin.val_rev]; omega

private lemma isLeftStep_rowRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsLeftStep (rectGridRowRevIso m n u) (rectGridRowRevIso m n v) ↔ IsLeftStep u v := by
  simp [isLeftStep_iff, Fin.rev_inj]

private lemma isRightStep_rowRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsRightStep (rectGridRowRevIso m n u) (rectGridRowRevIso m n v) ↔ IsRightStep u v := by
  simp [isRightStep_iff, Fin.rev_inj]

private lemma stepCount_map_rowRev_aux {m n : ℕ} (P Q : Fin m × Fin n → Fin m × Fin n → Prop)
    [DecidableRel P] [DecidableRel Q]
    (hPQ : ∀ x y, P (rectGridRowRevIso m n x) (rectGridRowRevIso m n y) ↔ Q x y)
    {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    (w.map (rectGridRowRevIso m n).toHom).darts.countP (fun d ↦ decide (P d.fst d.snd)) =
      w.darts.countP (fun d ↦ decide (Q d.fst d.snd)) := by
  induction w with
  | nil => simp
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_cons,
      List.countP_cons, List.countP_cons, ih]
    have hxy := hPQ x y; simp only [rectGridRowRevIso_apply] at hxy
    by_cases hq : Q x y <;> simp [hq, hxy]

/-- Row reversal maps downward steps to upward steps. -/
@[simp, grind =] lemma upStepCount_map_rowRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    upStepCount (w.map (rectGridRowRevIso m n).toHom) = downStepCount w := by
  rw [upStepCount_def, downStepCount_def]
  exact stepCount_map_rowRev_aux IsUpStep IsDownStep (fun _ _ ↦ isUpStep_rowRev_iff) w

/-- Row reversal maps upward steps to downward steps. -/
@[simp, grind =] lemma downStepCount_map_rowRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    downStepCount (w.map (rectGridRowRevIso m n).toHom) = upStepCount w := by
  rw [downStepCount_def, upStepCount_def]
  exact stepCount_map_rowRev_aux IsDownStep IsUpStep (fun _ _ ↦ isDownStep_rowRev_iff) w

/-- Row reversal preserves `Combinatorics.Grid.leftStepCount`. -/
@[simp, grind =] lemma leftStepCount_map_rowRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    leftStepCount (w.map (rectGridRowRevIso m n).toHom) = leftStepCount w := by
  rw [leftStepCount_def, leftStepCount_def]
  exact stepCount_map_rowRev_aux IsLeftStep IsLeftStep (fun _ _ ↦ isLeftStep_rowRev_iff) w

/-- Row reversal preserves `Combinatorics.Grid.rightStepCount`. -/
@[simp, grind =] lemma rightStepCount_map_rowRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    rightStepCount (w.map (rectGridRowRevIso m n).toHom) = rightStepCount w := by
  rw [rightStepCount_def, rightStepCount_def]
  exact stepCount_map_rowRev_aux IsRightStep IsRightStep (fun _ _ ↦ isRightStep_rowRev_iff) w

/-- Row reversal maps $(+, -)$-monotone walks to $(+, +)$-monotone walks. -/
lemma isMonotonePPWalk_map_rowRev_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    IsMonotonePPWalk (w.map (rectGridRowRevIso m n).toHom) ↔ IsMonotonePMWalk w := by
  rw [isMonotonePPWalk_iff, isMonotonePMWalk_iff, upStepCount_map_rowRev, leftStepCount_map_rowRev]

/-- Row reversal maps $(+, +)$-monotone walks to $(+, -)$-monotone walks. -/
lemma isMonotonePMWalk_map_rowRev_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    IsMonotonePMWalk (w.map (rectGridRowRevIso m n).toHom) ↔ IsMonotonePPWalk w := by
  rw [isMonotonePMWalk_iff, isMonotonePPWalk_iff, downStepCount_map_rowRev,
    leftStepCount_map_rowRev]

/-- Every $(+, +)$-monotone walk on a nonempty square grid $\Gamma_{k, k}$ extends to a
corner-to-corner $(+, +)$-monotone walk from $(0, 0)$ to $(k - 1, k - 1)$. -/
theorem IsMonotonePPWalk.exists_full_extension {k : ℕ} (hk : 0 < k) {u v : Fin k × Fin k}
    {w : (rectGridGraph k k).Walk u v} (hw : IsMonotonePPWalk w) :
    ∃ w' : (rectGridGraph k k).Walk (⟨0, hk⟩, ⟨0, hk⟩)
        (⟨k - 1, by omega⟩, ⟨k - 1, by omega⟩),
      IsMonotonePPWalk w' ∧ ∀ x ∈ w.support, x ∈ w'.support := by
  let z : Fin k := ⟨0, hk⟩; let last : Fin k := ⟨k - 1, by omega⟩
  have hpre1 : z ≤ u.1 := Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hpre2 : z ≤ u.2 := Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hpost1 : v.1 ≤ last := Fin.mk_le_mk.mpr (by omega)
  have hpost2 : v.2 ≤ last := Fin.mk_le_mk.mpr (by omega)
  let pPre := (vertDownWalk z hpre1).append (horizRightWalk u.1 hpre2)
  let pPost := (horizRightWalk v.1 hpost2).append (vertDownWalk last hpost1)
  have hpPre : IsMonotonePPWalk pPre := by
    rw [isMonotonePPWalk_iff, upStepCount_append, leftStepCount_append]; simp
  have hpPost : IsMonotonePPWalk pPost := by
    rw [isMonotonePPWalk_iff, upStepCount_append, leftStepCount_append]; simp
  refine ⟨(pPre.append w).append pPost, (hpPre.append hw).append hpPost, fun x hx ↦ ?_⟩
  simp only [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl (Or.inr hx)

/-- Every $(+, -)$-monotone walk on a nonempty square grid $\Gamma_{k, k}$ extends to a
corner-to-corner $(+, -)$-monotone walk from $(k - 1, 0)$ to $(0, k - 1)$. -/
theorem IsMonotonePMWalk.exists_full_extension {k : ℕ} (hk : 0 < k) {u v : Fin k × Fin k}
    {w : (rectGridGraph k k).Walk u v} (hw : IsMonotonePMWalk w) :
    ∃ w' : (rectGridGraph k k).Walk (⟨k - 1, by omega⟩, ⟨0, hk⟩)
        (⟨0, hk⟩, ⟨k - 1, by omega⟩),
      IsMonotonePMWalk w' ∧ ∀ x ∈ w.support, x ∈ w'.support := by
  obtain ⟨wExt, hwExt, hsupp⟩ :=
    ((isMonotonePPWalk_map_rowRev_iff w).mpr hw).exists_full_extension hk
  have hstart : (rectGridRowRevIso k k).toHom (⟨0, hk⟩, ⟨0, hk⟩) =
      ((⟨k - 1, by omega⟩ : Fin k), (⟨0, hk⟩ : Fin k)) := by ext <;> simp [Fin.val_rev]
  have hend : (rectGridRowRevIso k k).toHom (⟨k - 1, by omega⟩, ⟨k - 1, by omega⟩) =
      ((⟨0, hk⟩ : Fin k), (⟨k - 1, by omega⟩ : Fin k)) := by ext <;> simp [Fin.val_rev]; omega
  refine ⟨(wExt.map (rectGridRowRevIso k k).toHom).copy hstart hend, ?_, fun x hx ↦ ?_⟩
  · rw [isMonotonePMWalk_iff, downStepCount_copy, leftStepCount_copy]
    exact (isMonotonePMWalk_map_rowRev_iff wExt).mpr hwExt
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
    refine ⟨rectGridRowRevIso k k x, hsupp _ ?_, by ext <;> simp⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map]; exact ⟨x, hx, rfl⟩

end RowReversalAndExtensions

section DiagonalWalkSequences

/-- Diagonal boundary function $\min(u, (2k - 2) - u)$ bounding $|r - c|$ on diagonal
$r + c = u$ of the square grid $\Gamma_{k, k}$. -/
def diagBound (k u : ℕ) : ℤ :=
  min (u : ℤ) ((2 * k - 2 : ℤ) - u)

/-- Definitional unfolding of `Combinatorics.Grid.diagBound`. -/
lemma diagBound_def (k u : ℕ) :
    diagBound k u = min (u : ℤ) ((2 * k - 2 : ℤ) - u) := rfl

/-- Step-parity condition for a diagonal-offset sequence `f : ℕ → ℤ` on `[0, n]`: at each
diagonal `u ≤ n`, `u + f u` is even, and consecutive values change by `±1`. -/
def IsStepParityFn (n : ℕ) (f : ℕ → ℤ) : Prop :=
  (∀ u ≤ n, Even ((u : ℤ) + f u)) ∧ (∀ u < n, |f (u + 1) - f u| = 1)

/-- Definitional unfolding of `Combinatorics.Grid.IsStepParityFn`. -/
lemma isStepParityFn_def (n : ℕ) (f : ℕ → ℤ) :
    IsStepParityFn n f ↔
      (∀ u ≤ n, Even ((u : ℤ) + f u)) ∧ (∀ u < n, |f (u + 1) - f u| = 1) := Iff.rfl

private lemma isStepParityFn_diagBound (k : ℕ) :
    IsStepParityFn (2 * k - 2) (diagBound k) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [diagBound_def]
    rcases min_choice (u : ℤ) ((2 * k - 2 : ℤ) - u) with h | h <;> rw [h]
    · exact ⟨(u : ℤ), by omega⟩
    · exact ⟨(k : ℤ) - 1, by omega⟩
  · rw [diagBound_def, diagBound_def, abs_eq zero_le_one, min_def, min_def]
    have hk : 1 ≤ k := by omega
    omega

private lemma IsStepParityFn.neg {n : ℕ} {f : ℕ → ℤ} (hf : IsStepParityFn n f) :
    IsStepParityFn n (fun u ↦ - f u) :=
  ⟨fun u hu ↦ let ⟨r, hr⟩ := hf.1 u hu; ⟨(u : ℤ) - r, by dsimp; omega⟩,
   fun u hu ↦ by have h := hf.2 u hu; rw [abs_eq zero_le_one] at h ⊢; dsimp; omega⟩

private lemma IsStepParityFn.add_two {n : ℕ} {f : ℕ → ℤ} (hf : IsStepParityFn n f) :
    IsStepParityFn n (fun u ↦ f u + 2) :=
  ⟨fun u hu ↦ let ⟨r, hr⟩ := hf.1 u hu; ⟨r + 1, by dsimp; omega⟩,
   fun u hu ↦ by have h := hf.2 u hu; rw [abs_eq zero_le_one] at h ⊢; dsimp; omega⟩

private lemma IsStepParityFn.sub_two {n : ℕ} {f : ℕ → ℤ} (hf : IsStepParityFn n f) :
    IsStepParityFn n (fun u ↦ f u - 2) :=
  ⟨fun u hu ↦ let ⟨r, hr⟩ := hf.1 u hu; ⟨r - 1, by dsimp; omega⟩,
   fun u hu ↦ by have h := hf.2 u hu; rw [abs_eq zero_le_one] at h ⊢; dsimp; omega⟩

private lemma IsStepParityFn.min {n : ℕ} {f g : ℕ → ℤ} (hf : IsStepParityFn n f)
    (hg : IsStepParityFn n g) : IsStepParityFn n (fun u ↦ min (f u) (g u)) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp; rcases min_choice (f u) (g u) with h | h <;> rw [h]
    · exact hf.1 u hu
    · exact hg.1 u hu
  · obtain ⟨a, ha⟩ := hf.1 u (Nat.le_of_lt hu); obtain ⟨b, hb⟩ := hg.1 u (Nat.le_of_lt hu)
    have hfu := hf.2 u hu; have hgu := hg.2 u hu
    rw [abs_eq zero_le_one] at hfu hgu ⊢; dsimp; rw [min_def, min_def]; omega

private lemma IsStepParityFn.max {n : ℕ} {f g : ℕ → ℤ} (hf : IsStepParityFn n f)
    (hg : IsStepParityFn n g) : IsStepParityFn n (fun u ↦ max (f u) (g u)) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp; rcases max_choice (f u) (g u) with h | h <;> rw [h]
    · exact hf.1 u hu
    · exact hg.1 u hu
  · obtain ⟨a, ha⟩ := hf.1 u (Nat.le_of_lt hu); obtain ⟨b, hb⟩ := hg.1 u (Nat.le_of_lt hu)
    have hfu := hf.2 u hu; have hgu := hg.2 u hu
    rw [abs_eq zero_le_one] at hfu hgu ⊢; dsimp; rw [max_def, max_def]; omega

/-- A diagonal-offset sequence encoding a corner-to-corner $(+, +)$-monotone walk on
$\Gamma_{k, k}$: on diagonal $u = r + c \in [0, 2k - 2]$, `toFun u` represents $r - c$. -/
@[ext] structure DiagWalkSeq (k : ℕ) where
  /-- Diagonal offset `r - c` as a function of the diagonal index `u = r + c`. -/
  toFun : ℕ → ℤ
  /-- Step-parity condition on `[0, 2k - 2]`. -/
  stepParity : IsStepParityFn (2 * k - 2) toFun
  /-- Boundedness within the square grid `Fin k × Fin k`. -/
  abs_le_diagBound : ∀ u ≤ 2 * k - 2, |toFun u| ≤ diagBound k u

/-- Set of grid cells `(r, c) ∈ Fin k × Fin k` lying on the diagonal sequence `f`, i.e. satisfying
`f.toFun (r + c) = r - c`. -/
def diagSupport (k : ℕ) (f : DiagWalkSeq k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun rc ↦ f.toFun (rc.1.val + rc.2.val) = (rc.1.val : ℤ) - rc.2.val

/-- Definitional unfolding of `Combinatorics.Grid.diagSupport`. -/
lemma diagSupport_def (k : ℕ) (f : DiagWalkSeq k) :
    diagSupport k f =
      Finset.univ.filter fun rc ↦ f.toFun (rc.1.val + rc.2.val) = (rc.1.val : ℤ) - rc.2.val :=
  rfl

/-- Membership characterization for `Combinatorics.Grid.diagSupport`. -/
@[simp, grind =] lemma mem_diagSupport {k : ℕ} (f : DiagWalkSeq k) (rc : Fin k × Fin k) :
    rc ∈ diagSupport k f ↔ f.toFun (rc.1.val + rc.2.val) = (rc.1.val : ℤ) - rc.2.val := by
  simp [diagSupport_def]

private lemma isMonotonePPWalk_cons_step {m n : ℕ} {u y v : Fin m × Fin n}
    {hadj : (rectGridGraph m n).Adj u y} {p : (rectGridGraph m n).Walk y v}
    (hw : IsMonotonePPWalk (.cons hadj p)) :
    (IsDownStep u y ∨ IsRightStep u y) ∧ IsMonotonePPWalk p := by
  rw [isMonotonePPWalk_iff, upStepCount_cons, leftStepCount_cons] at hw
  have hu0 : ¬ IsUpStep u y := fun h ↦ by simp only [h, ↓reduceIte] at hw; omega
  have hl0 : ¬ IsLeftStep u y := fun h ↦ by simp only [h, ↓reduceIte] at hw; omega
  have hp : IsMonotonePPWalk p := by rw [isMonotonePPWalk_iff]; exact ⟨by omega, by omega⟩
  rcases rectGridGraph_adj_iff_step.mp hadj with h | h | h | h
  · exact (hu0 h).elim
  · exact ⟨Or.inl h, hp⟩
  · exact (hl0 h).elim
  · exact ⟨Or.inr h, hp⟩

private lemma getVert_sum_of_isMonotonePPWalk {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) (hw : IsMonotonePPWalk w) :
    ∀ i ≤ w.length, (w.getVert i).1.val + (w.getVert i).2.val = u.1.val + u.2.val + i := by
  induction w with
  | nil => intro i hi; simp only [SimpleGraph.Walk.length_nil, Nat.le_zero] at hi; subst hi; simp
  | @cons u y v hadj p ih =>
    intro i hi; obtain ⟨hstep, hp⟩ := isMonotonePPWalk_cons_step hw
    cases i with
    | zero => simp
    | succ j =>
      rw [SimpleGraph.Walk.length_cons] at hi
      rw [SimpleGraph.Walk.getVert_cons_succ, ih hp j (Nat.le_of_succ_le_succ hi)]
      rcases hstep with hd | hr
      · rw [isDownStep_iff] at hd; have h2 : (y.2 : ℕ) = u.2 := congrArg Fin.val hd.2; omega
      · rw [isRightStep_iff] at hr; have h1 : (y.1 : ℕ) = u.1 := congrArg Fin.val hr.1; omega

private lemma getVert_diff_succ_of_isMonotonePPWalk {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) (hw : IsMonotonePPWalk w) :
    ∀ i < w.length,
      |(((w.getVert (i + 1)).1.val : ℤ) - (w.getVert (i + 1)).2.val) -
        (((w.getVert i).1.val : ℤ) - (w.getVert i).2.val)| = 1 := by
  induction w with
  | nil => intro i hi; simp at hi
  | @cons u y v hadj p ih =>
    intro i hi; obtain ⟨hstep, hp⟩ := isMonotonePPWalk_cons_step hw
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
        abs_eq zero_le_one]
      rcases hstep with hd | hr
      · rw [isDownStep_iff] at hd; have h1 : (y.1 : ℕ) = u.1 + 1 := hd.1.symm
        have h2 : (y.2 : ℕ) = u.2 := congrArg Fin.val hd.2; omega
      · rw [isRightStep_iff] at hr; have h1 : (y.1 : ℕ) = u.1 := congrArg Fin.val hr.1
        have h2 : (y.2 : ℕ) = u.2 + 1 := hr.2.symm; omega
    | succ j => rw [SimpleGraph.Walk.length_cons] at hi; exact ih hp j (Nat.lt_of_succ_lt_succ hi)

private lemma exists_diagWalkSeq_of_full_isMonotonePPWalk {k : ℕ} (hk : 0 < k)
    {w : (rectGridGraph k k).Walk (⟨0, hk⟩, ⟨0, hk⟩)
      (⟨k - 1, by omega⟩, ⟨k - 1, by omega⟩)}
    (hw : IsMonotonePPWalk w) :
    ∃ f : DiagWalkSeq k, w.support.toFinset ⊆ diagSupport k f := by
  have hlen : w.length = 2 * k - 2 := by
    rw [SimpleGraph.Walk.isGeodesic_iff.mp hw.isGeodesic, rectGridGraph_dist, rectGridDist_def]
    dsimp only; omega
  have hsum := getVert_sum_of_isMonotonePPWalk w hw
  have hdiff := getVert_diff_succ_of_isMonotonePPWalk w hw
  let fFun : ℕ → ℤ := fun u ↦ ((w.getVert u).1.val : ℤ) - (w.getVert u).2.val
  have hfParity : IsStepParityFn (2 * k - 2) fFun := ⟨fun u hu ↦ by
    have hsu := hsum u (hlen ▸ hu); dsimp only at hsu
    exact ⟨((w.getVert u).1.val : ℤ), by simp only [fFun]; omega⟩,
    fun u hu ↦ hdiff u (hlen ▸ hu)⟩
  have hfBound : ∀ u ≤ 2 * k - 2, |fFun u| ≤ diagBound k u := fun u hu ↦ by
    have hsu := hsum u (hlen ▸ hu); dsimp only at hsu
    have h1 := (w.getVert u).1.isLt; have h2 := (w.getVert u).2.isLt
    rw [diagBound_def, abs_le, min_def]; simp only [fFun]; omega
  refine ⟨⟨fFun, hfParity, hfBound⟩, fun x hx ↦ ?_⟩
  rw [List.mem_toFinset, SimpleGraph.Walk.mem_support_iff_exists_getVert] at hx
  obtain ⟨i, hxi, hi⟩ := hx
  have hsi := hsum i hi; dsimp only at hsi; rw [hxi] at hsi
  rw [mem_diagSupport, hsi]; simp [fFun, hxi]

private def diagMin {k : ℕ} (f g : DiagWalkSeq k) : DiagWalkSeq k where
  toFun u := min (f.toFun u) (g.toFun u)
  stepParity := f.stepParity.min g.stepParity
  abs_le_diagBound u hu := by
    have hf := f.abs_le_diagBound u hu; have hg := g.abs_le_diagBound u hu
    rw [abs_le] at hf hg ⊢
    rcases min_choice (f.toFun u) (g.toFun u) with h | h <;> rw [h] <;> omega

private def diagMax {k : ℕ} (f g : DiagWalkSeq k) : DiagWalkSeq k where
  toFun u := max (f.toFun u) (g.toFun u)
  stepParity := f.stepParity.max g.stepParity
  abs_le_diagBound u hu := by
    have hf := f.abs_le_diagBound u hu; have hg := g.abs_le_diagBound u hu
    rw [abs_le] at hf hg ⊢
    rcases max_choice (f.toFun u) (g.toFun u) with h | h <;> rw [h] <;> omega

private def insertDiag {k : ℕ} (f : DiagWalkSeq k) :
    List (DiagWalkSeq k) → List (DiagWalkSeq k)
  | [] => [f]
  | g :: gs => diagMin f g :: insertDiag (diagMax f g) gs

private def sortDiags {k : ℕ} : List (DiagWalkSeq k) → List (DiagWalkSeq k)
  | [] => []
  | f :: fs => insertDiag f (sortDiags fs)

private lemma length_insertDiag {k : ℕ} (f : DiagWalkSeq k) (gs : List (DiagWalkSeq k)) :
    (insertDiag f gs).length = gs.length + 1 := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih => simp [insertDiag, ih]

private lemma length_sortDiags {k : ℕ} (fs : List (DiagWalkSeq k)) :
    (sortDiags fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sortDiags, length_insertDiag, ih]

private lemma mem_insertDiag_toFun_left {k : ℕ} (f : DiagWalkSeq k) (gs : List (DiagWalkSeq k))
    (u : ℕ) : ∃ h ∈ insertDiag f gs, h.toFun u = f.toFun u := by
  induction gs generalizing f with
  | nil => exact ⟨f, by simp [insertDiag], rfl⟩
  | cons g gs ih =>
    rcases le_total (f.toFun u) (g.toFun u) with hle | hle
    · exact ⟨diagMin f g, by simp [insertDiag], by simp [diagMin, min_eq_left hle]⟩
    · obtain ⟨h, hh, hval⟩ := ih (diagMax f g)
      exact ⟨h, by simp [insertDiag, hh], by simp [hval, diagMax, max_eq_left hle]⟩

private lemma mem_insertDiag_toFun_right {k : ℕ} (f : DiagWalkSeq k) (gs : List (DiagWalkSeq k))
    {g : DiagWalkSeq k} (hg : g ∈ gs) (u : ℕ) :
    ∃ h ∈ insertDiag f gs, h.toFun u = g.toFun u := by
  induction gs generalizing f with
  | nil => simp at hg
  | cons g₀ gs ih =>
    rw [List.mem_cons] at hg
    rcases hg with rfl | hg
    · rcases le_total (f.toFun u) (g.toFun u) with hle | hle
      · obtain ⟨h, hh, hval⟩ := mem_insertDiag_toFun_left (diagMax f g) gs u
        exact ⟨h, by simp [insertDiag, hh], by simp [hval, diagMax, max_eq_right hle]⟩
      · exact ⟨diagMin f g, by simp [insertDiag], by simp [diagMin, min_eq_right hle]⟩
    · obtain ⟨h, hh, hval⟩ := ih (diagMax f g₀) hg
      exact ⟨h, by simp [insertDiag, hh], hval⟩

private lemma insertDiag_toFun_mem {k : ℕ} (f : DiagWalkSeq k) (gs : List (DiagWalkSeq k))
    {h : DiagWalkSeq k} (hh : h ∈ insertDiag f gs) (u : ℕ) :
    h.toFun u = f.toFun u ∨ ∃ g ∈ gs, h.toFun u = g.toFun u := by
  induction gs generalizing f with
  | nil => simp only [insertDiag, List.mem_singleton] at hh; subst hh; exact Or.inl rfl
  | cons g₀ gs ih =>
    simp only [insertDiag, List.mem_cons] at hh
    rcases hh with rfl | hh
    · rcases min_choice (f.toFun u) (g₀.toFun u) with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨g₀, List.mem_cons_self, hm⟩
    · rcases ih (diagMax f g₀) hh with hm | ⟨g, hg, hv⟩
      · rcases max_choice (f.toFun u) (g₀.toFun u) with hm' | hm'
        · exact Or.inl (hm.trans hm')
        · exact Or.inr ⟨g₀, List.mem_cons_self, hm.trans hm'⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem g₀ hg, hv⟩

private lemma mem_sortDiags_toFun {k : ℕ} {fs : List (DiagWalkSeq k)} {f : DiagWalkSeq k}
    (hf : f ∈ fs) (u : ℕ) : ∃ g ∈ sortDiags fs, g.toFun u = f.toFun u := by
  induction fs with
  | nil => simp at hf
  | cons f₀ fs ih =>
    rw [List.mem_cons] at hf; rcases hf with rfl | hf
    · exact mem_insertDiag_toFun_left f (sortDiags fs) u
    · obtain ⟨g, hg, hval⟩ := ih hf
      obtain ⟨h, hh, hval'⟩ := mem_insertDiag_toFun_right f₀ (sortDiags fs) hg u
      exact ⟨h, hh, hval'.trans hval⟩

private lemma pairwise_insertDiag {k : ℕ} (f : DiagWalkSeq k) {gs : List (DiagWalkSeq k)}
    (hgs : gs.Pairwise fun a b ↦ ∀ u ≤ 2 * k - 2, a.toFun u ≤ b.toFun u) :
    (insertDiag f gs).Pairwise fun a b ↦ ∀ u ≤ 2 * k - 2, a.toFun u ≤ b.toFun u := by
  induction gs generalizing f with
  | nil => simp [insertDiag]
  | cons g₀ gs ih =>
    rw [List.pairwise_cons] at hgs; rw [insertDiag, List.pairwise_cons]
    refine ⟨fun h hh u hu ↦ ?_, ih (diagMax f g₀) hgs.2⟩
    rcases insertDiag_toFun_mem (diagMax f g₀) gs hh u with hval | ⟨g, hg, hval⟩
    · rw [hval]; simp [diagMin, diagMax]
    · rw [hval]; exact (min_le_right (f.toFun u) (g₀.toFun u)).trans (hgs.1 g hg u hu)

private lemma pairwise_getElem_of_sortDiags {k : ℕ} (fs : List (DiagWalkSeq k)) :
    ∀ (i j : Fin (sortDiags fs).length), i ≤ j →
      ∀ u ≤ 2 * k - 2, (sortDiags fs)[i.val].toFun u ≤ (sortDiags fs)[j.val].toFun u := by
  have hp : (sortDiags fs).Pairwise fun a b ↦ ∀ u ≤ 2 * k - 2, a.toFun u ≤ b.toFun u := by
    induction fs with
    | nil => simp [sortDiags]
    | cons f fs ih => exact pairwise_insertDiag f ih
  rw [List.pairwise_iff_getElem] at hp
  intro i j hij u hu
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact hp i.val j.val i.isLt j.isLt hlt u hu

private def clampBoundAddTwo {k : ℕ} (prev cur : DiagWalkSeq k) : DiagWalkSeq k where
  toFun u := min (diagBound k u) (max (cur.toFun u) (prev.toFun u + 2))
  stepParity := (isStepParityFn_diagBound k).min (cur.stepParity.max prev.stepParity.add_two)
  abs_le_diagBound u hu := by
    have hcur := cur.abs_le_diagBound u hu; rw [abs_le] at hcur ⊢
    rcases min_choice (diagBound k u) (max (cur.toFun u) (prev.toFun u + 2)) with h | h
    · rw [h]; exact ⟨by omega, le_rfl⟩
    · have hle : max (cur.toFun u) (prev.toFun u + 2) ≤ diagBound k u := by
        rw [← h]; exact min_le_left _ _
      rw [h]; exact ⟨by omega, hle⟩

private def clampNegBoundSubTwo {k : ℕ} (cur next : DiagWalkSeq k) : DiagWalkSeq k where
  toFun u := max (-diagBound k u) (min (cur.toFun u) (next.toFun u - 2))
  stepParity := (isStepParityFn_diagBound k).neg.max (cur.stepParity.min next.stepParity.sub_two)
  abs_le_diagBound u hu := by
    have hcur := cur.abs_le_diagBound u hu; rw [abs_le] at hcur ⊢
    rcases max_choice (-diagBound k u) (min (cur.toFun u) (next.toFun u - 2)) with h | h
    · rw [h]; exact ⟨le_rfl, by omega⟩
    · rw [h]; exact ⟨by omega, (min_le_left _ _).trans hcur.2⟩

private def forwardSweepFin {k p : ℕ} (f : Fin p → DiagWalkSeq k) :
    ∀ i : ℕ, i < p → DiagWalkSeq k
  | 0, hi => f ⟨0, hi⟩
  | i + 1, hi => clampBoundAddTwo (forwardSweepFin f i (by omega)) (f ⟨i + 1, hi⟩)

private def backwardSweepAux {k p : ℕ} (z : Fin p → DiagWalkSeq k) (hp : 0 < p) :
    ∀ d : ℕ, d < p → DiagWalkSeq k
  | 0, _ => z ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  | d + 1, hd =>
    clampNegBoundSubTwo (z ⟨p - 1 - (d + 1), by omega⟩) (backwardSweepAux z hp d (by omega))

private def expandDiags {k p : ℕ} (f : Fin p → DiagWalkSeq k) : Fin p → DiagWalkSeq k :=
  fun i ↦ backwardSweepAux (fun j ↦ forwardSweepFin f j.val j.isLt) (Fin.pos i) (p - 1 - i.val)
    (by omega)

private lemma expandDiags_eq_of_val {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    (i : Fin p) {b : ℕ} (hb : b < p) (h : i.val = b) :
    expandDiags f i = expandDiags f ⟨b, hb⟩ := by congr 1; exact Fin.ext h

private lemma expandDiags_last {k p : ℕ} (f : Fin p → DiagWalkSeq k) (hp : 0 < p) :
    expandDiags f ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
      forwardSweepFin f (p - 1) (Nat.sub_lt hp Nat.one_pos) := by
  simp [expandDiags, backwardSweepAux]

private lemma forwardSweepFin_congr {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    {a b : ℕ} (ha : a < p) (hb : b < p) (hab : a = b) :
    forwardSweepFin f a ha = forwardSweepFin f b hb := by subst hab; rfl

private lemma expandDiags_lt {k p : ℕ} (f : Fin p → DiagWalkSeq k) {i : ℕ} (hi : i + 1 < p) :
    expandDiags f ⟨i, by omega⟩ =
      clampNegBoundSubTwo (forwardSweepFin f i (by omega)) (expandDiags f ⟨i + 1, hi⟩) := by
  dsimp only [expandDiags]
  have hi' : p - 1 - (p - 1 - (i + 1) + 1) = i := by omega
  have haux :
      backwardSweepAux (fun j : Fin p ↦ forwardSweepFin f j.val j.isLt) (by omega)
        (p - 1 - i) (by omega) =
      backwardSweepAux (fun j : Fin p ↦ forwardSweepFin f j.val j.isLt) (by omega)
        ((p - 1 - (i + 1)) + 1) (by omega) := by congr 1; omega
  rw [haux, backwardSweepAux]; congr 1; ext; simp [hi']

private lemma expandDiags_sub_succ {k p : ℕ} (f : Fin p → DiagWalkSeq k) {d : ℕ} (hd : d + 1 < p) :
    expandDiags f ⟨p - 1 - (d + 1), by omega⟩ =
      clampNegBoundSubTwo (forwardSweepFin f (p - 1 - (d + 1)) (by omega))
        (expandDiags f ⟨p - 1 - d, by omega⟩) := by
  rw [expandDiags_lt f (i := p - 1 - (d + 1)) (by omega),
    expandDiags_eq_of_val f _ (by omega : p - 1 - d < p) (by dsimp; omega)]

private lemma forwardSweep_mono {k p : ℕ} (f : Fin p → DiagWalkSeq k) {u : ℕ} (hu : u ≤ 2 * k - 2) :
    ∀ (i j : ℕ) (_ : i ≤ j) (hj : j < p),
      (forwardSweepFin f i (by omega)).toFun u ≤ (forwardSweepFin f j hj).toFun u := by
  intro i j hij hj; induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have hb := (forwardSweepFin f j (by omega)).abs_le_diagBound u hu; rw [abs_le] at hb
      rw [forwardSweepFin, clampBoundAddTwo]; dsimp; simp only [min_def, max_def]; omega

private lemma forwardSweep_ge_and_range {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    (hsort : ∀ i j : Fin p, i ≤ j → ∀ u ≤ 2 * k - 2, (f i).toFun u ≤ (f j).toFun u)
    {u : ℕ} (hu : u ≤ 2 * k - 2) :
    ∀ (i : ℕ) (hi : i < p), (f ⟨i, hi⟩).toFun u ≤ (forwardSweepFin f i hi).toFun u ∧
      ∀ x : ℤ, (f ⟨i, hi⟩).toFun u ≤ x → x ≤ (forwardSweepFin f i hi).toFun u →
        Even ((u : ℤ) + x) →
        ∃ m : Fin p, m.val ≤ i ∧ (forwardSweepFin f m.val m.isLt).toFun u = x := by
  intro i hi; induction i with
  | zero =>
    exact ⟨le_rfl, fun x h1 h2 _ ↦ ⟨⟨0, hi⟩, le_rfl, by rw [forwardSweepFin] at h2 ⊢; omega⟩⟩
  | succ i ih =>
    obtain ⟨_, ihrange⟩ := ih (by omega)
    have hfi := hsort ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.mk_le_mk.mpr (by omega)) u hu
    have hbf := (f ⟨i + 1, hi⟩).abs_le_diagBound u hu; rw [abs_le] at hbf
    have hle : (f ⟨i + 1, hi⟩).toFun u ≤ (forwardSweepFin f (i + 1) hi).toFun u := by
      rw [forwardSweepFin, clampBoundAddTwo]; dsimp; simp only [min_def, max_def]; omega
    refine ⟨hle, fun x hx1 hx2 hxeven ↦ ?_⟩
    by_cases hxz : x ≤ (forwardSweepFin f i (by omega)).toFun u
    · obtain ⟨m, hmle, hmval⟩ := ihrange x (hfi.trans hx1) hxz hxeven
      exact ⟨m, by omega, hmval⟩
    · refine ⟨⟨i + 1, hi⟩, le_rfl, ?_⟩
      obtain ⟨r1, hr1⟩ := (f ⟨i + 1, hi⟩).stepParity.1 u hu
      obtain ⟨r2, hr2⟩ := (forwardSweepFin f i (by omega)).stepParity.1 u hu
      obtain ⟨rx, hrx⟩ := hxeven
      rw [forwardSweepFin, clampBoundAddTwo] at hx2 ⊢
      dsimp at hx2 ⊢; simp only [min_def, max_def] at hx2 ⊢; omega

private lemma forwardSweep_lower_bound {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    {u : ℕ} (hu : u ≤ 2 * k - 2) :
    ∀ (i : ℕ) (hi : i < p),
      min (diagBound k u) (-diagBound k u + 2 * (i : ℤ)) ≤ (forwardSweepFin f i hi).toFun u := by
  intro i hi; induction i with
  | zero =>
    have h0 := (f ⟨0, hi⟩).abs_le_diagBound u hu; rw [abs_le] at h0
    rw [forwardSweepFin]; simp only [min_def]; omega
  | succ i ih =>
    have hprev := ih (by omega)
    rw [forwardSweepFin, clampBoundAddTwo]; dsimp; simp only [min_def, max_def] at hprev ⊢; omega

private lemma backwardSweep_le_and_range {k p : ℕ} (f : Fin p → DiagWalkSeq k) (hp : 0 < p)
    {u : ℕ} (hu : u ≤ 2 * k - 2) :
    ∀ (d : ℕ) (hd : d < p),
      (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u ≤
          (forwardSweepFin f (p - 1 - d) (by omega)).toFun u ∧
        ∀ x : ℤ, (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u ≤ x →
          x ≤ (forwardSweepFin f (p - 1 - d) (by omega)).toFun u → Even ((u : ℤ) + x) →
          ∃ m : Fin p, p - 1 - d ≤ m.val ∧ (expandDiags f m).toFun u = x := by
  intro d hd; induction d with
  | zero =>
    have hltp : p - 1 < p := Nat.sub_lt hp Nat.one_pos
    rw [expandDiags_eq_of_val f _ hltp (by simp),
      forwardSweepFin_congr f (by omega) hltp (by omega : p - 1 - 0 = p - 1),
      expandDiags_last f hp]
    refine ⟨le_rfl, fun x h1 h2 _ ↦ ⟨⟨p - 1, hltp⟩, by dsimp; omega, ?_⟩⟩
    rw [forwardSweepFin_congr f (by omega) hltp (by omega)] at h1 h2
    rw [expandDiags_last f hp]; omega
  | succ d ih =>
    obtain ⟨_, ihrange⟩ := ih (by omega); have hlt := expandDiags_sub_succ f hd
    have hzm := forwardSweep_mono f hu (p - 1 - (d + 1)) (p - 1 - d) (by omega) (by omega)
    have hbz := (forwardSweepFin f (p - 1 - (d + 1)) (by omega)).abs_le_diagBound u hu
    rw [abs_le] at hbz
    have hle : (expandDiags f ⟨p - 1 - (d + 1), by omega⟩).toFun u ≤
        (forwardSweepFin f (p - 1 - (d + 1)) (by omega)).toFun u := by
      rw [hlt, clampNegBoundSubTwo]; dsimp; simp only [min_def, max_def]; omega
    refine ⟨hle, fun x hx1 hx2 hxeven ↦ ?_⟩
    by_cases hxf : (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u ≤ x
    · obtain ⟨m, hmge, hmval⟩ := ihrange x hxf (hx2.trans hzm) hxeven; exact ⟨m, by omega, hmval⟩
    · refine ⟨⟨p - 1 - (d + 1), by omega⟩, le_rfl, ?_⟩
      obtain ⟨r1, hr1⟩ := (forwardSweepFin f (p - 1 - (d + 1)) (by omega)).stepParity.1 u hu
      obtain ⟨r2, hr2⟩ := (expandDiags f ⟨p - 1 - d, by omega⟩).stepParity.1 u hu
      obtain ⟨rx, hrx⟩ := hxeven
      rw [hlt, clampNegBoundSubTwo] at hx1 ⊢
      dsimp at hx1 ⊢; simp only [min_def, max_def] at hx1 ⊢; omega

private lemma expandDiags_hits_all {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    (hsort : ∀ i j : Fin p, i ≤ j → ∀ u ≤ 2 * k - 2, (f i).toFun u ≤ (f j).toFun u)
    (i : Fin p) {u : ℕ} (hu : u ≤ 2 * k - 2) :
    ∃ m : Fin p, (expandDiags f m).toFun u = (f i).toFun u := by
  have hp : 0 < p := Fin.pos i
  obtain ⟨hle_f, hfrange⟩ := forwardSweep_ge_and_range f hsort hu i.val i.isLt
  obtain ⟨m₁, _, hm₁val⟩ := hfrange ((f i).toFun u) le_rfl hle_f ((f i).stepParity.1 u hu)
  have hbl := backwardSweep_le_and_range f hp hu (p - 1 - m₁.val) (by omega)
  rw [expandDiags_eq_of_val f _ m₁.isLt (by dsimp; omega),
    forwardSweepFin_congr f (by omega) m₁.isLt (by omega), hm₁val] at hbl
  exact ⟨(hbl.2 ((f i).toFun u) hbl.1 le_rfl ((f i).stepParity.1 u hu)).choose,
    (hbl.2 ((f i).toFun u) hbl.1 le_rfl ((f i).stepParity.1 u hu)).choose_spec.2⟩

private lemma expandDiags_ge_of_le_diagBound {k p : ℕ} (f : Fin p → DiagWalkSeq k) (hp : 0 < p)
    {u : ℕ} (hu : u ≤ 2 * k - 2) (hB : (p : ℤ) - 1 ≤ diagBound k u) :
    ∀ (d : ℕ) (hd : d < p),
      -diagBound k u + 2 * ((p - 1 - d : ℕ) : ℤ) ≤
        (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u := by
  intro d hd; induction d with
  | zero =>
    have hltp : p - 1 < p := Nat.sub_lt hp Nat.one_pos
    rw [expandDiags_eq_of_val f _ hltp (by simp), expandDiags_last f hp]
    have hfl := forwardSweep_lower_bound f hu (p - 1) hltp; simp only [min_def] at hfl; omega
  | succ d ih =>
    have hnext := ih (by omega); have hlt := expandDiags_sub_succ f hd
    have hfl := forwardSweep_lower_bound f hu (p - 1 - (d + 1)) (by omega)
    rw [hlt, clampNegBoundSubTwo]; dsimp; simp only [min_def, max_def] at hfl ⊢; omega

private lemma expandDiags_spacing {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    {u : ℕ} (hu : u ≤ 2 * k - 2) (hB : (p : ℤ) - 1 ≤ diagBound k u) {i : ℕ} (hi : i + 1 < p) :
    (expandDiags f ⟨i, by omega⟩).toFun u + 2 ≤ (expandDiags f ⟨i + 1, hi⟩).toFun u := by
  have hge := expandDiags_ge_of_le_diagBound f (by omega) hu hB (p - 1 - (i + 1)) (by omega)
  rw [expandDiags_eq_of_val f _ hi (by dsimp; omega)] at hge
  rw [expandDiags_lt f hi, clampNegBoundSubTwo]; dsimp; simp only [min_def, max_def]; omega

private lemma expandDiags_mono {k p : ℕ} (f : Fin p → DiagWalkSeq k)
    {u : ℕ} (hu : u ≤ 2 * k - 2) {i j : Fin p} (hij : i ≤ j) :
    (expandDiags f i).toFun u ≤ (expandDiags f j).toFun u := by
  have hstep : ∀ (a : ℕ) (ha : a + 1 < p),
      (expandDiags f ⟨a, by omega⟩).toFun u ≤ (expandDiags f ⟨a + 1, ha⟩).toFun u := fun a ha ↦ by
    have hb := (expandDiags f ⟨a + 1, ha⟩).abs_le_diagBound u hu; rw [abs_le] at hb
    rw [expandDiags_lt f ha, clampNegBoundSubTwo]; dsimp; simp only [min_def, max_def]; omega
  have hdiff : ∀ (d a : ℕ) (hda : a + d < p),
      (expandDiags f ⟨a, by omega⟩).toFun u ≤ (expandDiags f ⟨a + d, hda⟩).toFun u := by
    intro d; induction d with
    | zero => intro _ _; exact le_rfl
    | succ d ih => intro a hda; exact (ih a (by omega)).trans (hstep (a + d) hda)
  have hsub := hdiff (j.val - i.val) i.val (by omega)
  have hi_eq := (expandDiags_eq_of_val f i i.isLt rfl).symm
  have hj_eq := expandDiags_eq_of_val f ⟨i.val + (j.val - i.val), by omega⟩ j.isLt (by dsimp; omega)
  rw [hi_eq, hj_eq] at hsub; exact hsub

private lemma expandDiags_le_of_diagBound_lt {k p : ℕ} (f : Fin p → DiagWalkSeq k) (hp : 0 < p)
    {u : ℕ} (hu : u ≤ 2 * k - 2) : ∀ (d : ℕ) (hd : d < p),
      (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u ≤
        max (-diagBound k u) (diagBound k u - 2 * (d : ℤ)) := by
  intro d hd; induction d with
  | zero =>
    have hltp : p - 1 < p := Nat.sub_lt hp Nat.one_pos
    rw [expandDiags_eq_of_val f _ hltp (by simp), expandDiags_last f hp]
    have hbu := (forwardSweepFin f (p - 1) hltp).abs_le_diagBound u hu; rw [abs_le] at hbu
    simp only [max_def]; omega
  | succ d ih =>
    have hnext := ih (by omega); have hlt := expandDiags_sub_succ f hd
    rw [hlt, clampNegBoundSubTwo]; dsimp; simp only [min_def, max_def] at hnext ⊢; omega

private lemma expandDiags_covers_border {k p : ℕ} (f : Fin p → DiagWalkSeq k) (hp : 0 < p)
    {u : ℕ} (hu : u ≤ 2 * k - 2) (hB : diagBound k u < (p : ℤ) - 1)
    {x : ℤ} (hx : |x| ≤ diagBound k u) (hxeven : Even ((u : ℤ) + x)) :
    ∃ m : Fin p, (expandDiags f m).toFun u = x := by
  have hltp : p - 1 < p := Nat.sub_lt hp Nat.one_pos
  have hlast : (expandDiags f ⟨p - 1, hltp⟩).toFun u = diagBound k u := by
    rw [expandDiags_last f hp]; have hfl := forwardSweep_lower_bound f hu (p - 1) hltp
    have hbu := (forwardSweepFin f (p - 1) hltp).abs_le_diagBound u hu; rw [abs_le] at hbu
    simp only [min_def] at hfl; omega
  have hstep : ∀ (d : ℕ) (hd : d < p), ∀ y : ℤ,
      (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u ≤ y → y ≤ diagBound k u →
        Even ((u : ℤ) + y) → ∃ m : Fin p, (expandDiags f m).toFun u = y := by
    intro d hd; induction d with
    | zero =>
      intro y hy1 hy2 _; rw [expandDiags_eq_of_val f _ hltp (by simp), hlast] at hy1
      exact ⟨⟨p - 1, hltp⟩, by rw [hlast]; omega⟩
    | succ d ih =>
      intro y hy1 hy2 hyeven
      by_cases hynext : (expandDiags f ⟨p - 1 - d, by omega⟩).toFun u ≤ y
      · exact ih (by omega) y hynext hy2 hyeven
      · refine ⟨⟨p - 1 - (d + 1), by omega⟩, ?_⟩
        have hle_next := expandDiags_le_of_diagBound_lt f hp hu d (by omega)
        have hfl := forwardSweep_lower_bound f hu (p - 1 - (d + 1)) (by omega)
        have hlt := expandDiags_sub_succ f hd
        obtain ⟨r1, hr1⟩ := (expandDiags f ⟨p - 1 - d, by omega⟩).stepParity.1 u hu
        obtain ⟨ry, hry⟩ := hyeven
        rw [hlt, clampNegBoundSubTwo] at hy1 ⊢
        dsimp at hy1 ⊢; simp only [min_def, max_def] at hle_next hfl hy1 ⊢; omega
  have hfirst_le := expandDiags_le_of_diagBound_lt f hp hu (p - 1) hltp
  rw [expandDiags_eq_of_val f _ hp (by dsimp; omega)] at hfirst_le
  have hfirst_ge := (expandDiags f ⟨0, hp⟩).abs_le_diagBound u hu
  rw [abs_le] at hfirst_ge hx; simp only [max_def] at hfirst_le
  have hstep0 := hstep (p - 1) hltp x
  rw [expandDiags_eq_of_val f _ hp (by dsimp; omega)] at hstep0
  exact hstep0 (by omega) hx.2 hxeven

/-- Middle diagonal band of `Fin k × Fin k` consisting of cells `(r, c)` with
`p - 1 ≤ r + c ≤ 2k - 1 - p`. -/
def middleBand (k p : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun rc ↦ p - 1 ≤ rc.1.val + rc.2.val ∧ rc.1.val + rc.2.val ≤ 2 * k - 1 - p

/-- Definitional unfolding of `Combinatorics.Grid.middleBand`. -/
lemma middleBand_def (k p : ℕ) :
    middleBand k p =
      Finset.univ.filter fun rc ↦
        p - 1 ≤ rc.1.val + rc.2.val ∧ rc.1.val + rc.2.val ≤ 2 * k - 1 - p := rfl

/-- Membership characterization for `Combinatorics.Grid.middleBand`. -/
@[simp, grind =] lemma mem_middleBand {k p : ℕ} (rc : Fin k × Fin k) :
    rc ∈ middleBand k p ↔ p - 1 ≤ rc.1.val + rc.2.val ∧ rc.1.val + rc.2.val ≤ 2 * k - 1 - p := by
  simp [middleBand_def]

/-- Lower bound on `Combinatorics.Grid.diagBound` inside `Combinatorics.Grid.middleBand`. -/
lemma diagBound_ge_of_mem_middleBand {k p : ℕ} (hp : 0 < p)
    {rc : Fin k × Fin k} (hrc : rc ∈ middleBand k p) :
    (p : ℤ) - 1 ≤ diagBound k (rc.1.val + rc.2.val) := by
  rw [mem_middleBand] at hrc; rw [diagBound_def, le_min_iff]; omega

/-- Strict upper bound on `Combinatorics.Grid.diagBound` outside `Combinatorics.Grid.middleBand`. -/
lemma diagBound_lt_of_notMem_middleBand {k p : ℕ} {rc : Fin k × Fin k}
    (hrc : rc ∉ middleBand k p) : diagBound k (rc.1.val + rc.2.val) < (p : ℤ) - 1 := by
  rw [mem_middleBand] at hrc; have h1 := rc.1.isLt; have h2 := rc.2.isLt
  rw [diagBound_def, min_lt_iff]; omega

/-- Two-sweep separation lemma for a family of `p` $(+, +)$-monotone walks on $\Gamma_{k, k}$. -/
lemma expandPPFamily {k p : ℕ} (hk : 0 < k)
    (P : Fin p → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v)
    (hP : ∀ i, IsMonotonePPWalk (P i).2.2) :
    ∃ P' : Fin p → DiagWalkSeq k,
      (Finset.univ.biUnion fun i ↦ (P i).2.2.support.toFinset) ⊆
        (Finset.univ.biUnion fun i ↦ diagSupport k (P' i)) ∧
      (∀ i j : Fin p, ∀ u ≤ 2 * k - 2, i ≤ j → (P' i).toFun u ≤ (P' j).toFun u) ∧
      (∀ i j : Fin p, i < j → ∀ u ≤ 2 * k - 2, (p : ℤ) - 1 ≤ diagBound k u →
        (P' i).toFun u + 2 ≤ (P' j).toFun u) ∧
      (∀ rc : Fin k × Fin k, rc ∉ middleBand k p → 0 < p →
        ∃ i : Fin p, rc ∈ diagSupport k (P' i)) := by
  have hraw : ∀ i : Fin p, ∃ f : DiagWalkSeq k, (P i).2.2.support.toFinset ⊆ diagSupport k f := by
    intro i; obtain ⟨w', hw', hsupp⟩ := (hP i).exists_full_extension hk
    obtain ⟨f, hf⟩ := exists_diagWalkSeq_of_full_isMonotonePPWalk hk hw'
    exact ⟨f, fun x hx ↦ hf (List.mem_toFinset.mpr (hsupp x (List.mem_toFinset.mp hx)))⟩
  choose f₀ hf₀ using hraw
  have hlen : (sortDiags (List.ofFn f₀)).length = p := by simp [length_sortDiags]
  let f : Fin p → DiagWalkSeq k := fun i ↦ (sortDiags (List.ofFn f₀))[i.val]'(hlen.symm ▸ i.isLt)
  have hsort : ∀ i j : Fin p, i ≤ j → ∀ u ≤ 2 * k - 2, (f i).toFun u ≤ (f j).toFun u :=
    fun i j hij u hu ↦ pairwise_getElem_of_sortDiags (List.ofFn f₀)
      ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩ hij u hu
  refine ⟨expandDiags f, ?_, fun i j u hu hij ↦ expandDiags_mono f hu hij, ?_, ?_⟩
  · intro rc hrc; rw [Finset.mem_biUnion] at hrc ⊢; obtain ⟨i, _, hi⟩ := hrc
    have hi' := (mem_diagSupport _ _).mp (hf₀ i hi)
    have hsum : rc.1.val + rc.2.val ≤ 2 * k - 2 := by
      have h1 := rc.1.isLt; have h2 := rc.2.isLt; omega
    obtain ⟨g, hg, hgval⟩ := mem_sortDiags_toFun (List.mem_ofFn.mpr ⟨i, rfl⟩) (rc.1.val + rc.2.val)
    obtain ⟨j, hj1, hj2⟩ := List.getElem_of_mem hg
    let jf : Fin p := ⟨j, hlen ▸ hj1⟩
    have hjf : (f jf).toFun (rc.1.val + rc.2.val) = (f₀ i).toFun (rc.1.val + rc.2.val) := by
      change (sortDiags (List.ofFn f₀))[j].toFun (rc.1.val + rc.2.val) = _; rw [hj2, hgval]
    obtain ⟨m, hm⟩ := expandDiags_hits_all f hsort jf hsum
    exact ⟨m, Finset.mem_univ m, (mem_diagSupport _ _).mpr (by rw [hm, hjf, hi'])⟩
  · intro i j hij u hu hB
    let i1 : Fin p := ⟨i.val + 1, by omega⟩
    have h1 := expandDiags_spacing f hu hB (i := i.val) (by omega)
    have h2 : (expandDiags f i1).toFun u ≤ (expandDiags f j).toFun u :=
      expandDiags_mono f hu (Fin.mk_le_mk.mpr (by omega))
    rw [expandDiags_eq_of_val f _ i.isLt rfl, (expandDiags_eq_of_val f i i.isLt rfl).symm,
      expandDiags_eq_of_val f _ i1.isLt rfl] at h1
    linarith
  · intro rc hrc hp
    have hsum : rc.1.val + rc.2.val ≤ 2 * k - 2 := by
      have h1 := rc.1.isLt; have h2 := rc.2.isLt; omega
    have hx : |((rc.1.val : ℤ) - rc.2.val)| ≤ diagBound k (rc.1.val + rc.2.val) := by
      have h1 := rc.1.isLt; have h2 := rc.2.isLt; rw [diagBound_def, abs_le, min_def]; omega
    obtain ⟨m, hm⟩ := expandDiags_covers_border f hp hsum (diagBound_lt_of_notMem_middleBand hrc) hx
      ⟨(rc.1.val : ℤ), by omega⟩
    exact ⟨m, (mem_diagSupport _ _).mpr hm⟩

private lemma card_compl_middleBand_le {k p : ℕ} (hp : 0 < p) (hpk : p ≤ k) :
    (Finset.univ \ middleBand k p).card ≤ (p - 1) * p := by
  by_cases hp1 : p = 1
  · subst hp1
    have hemp : (Finset.univ \ middleBand k 1 : Finset (Fin k × Fin k)) = ∅ := by
      ext rc; have h1 := rc.1.isLt; have h2 := rc.2.isLt
      simp only [Finset.mem_sdiff, Finset.mem_univ, mem_middleBand, true_and,
        Finset.notMem_empty, iff_false, not_not]; omega
    rw [hemp]; simp only [Finset.card_empty, Nat.zero_le]
  have hp2 : 2 ≤ p := by omega
  let g : Fin k × Fin k → Fin (p - 1) × Fin p := fun rc ↦
    if h : rc.1.val + rc.2.val < p - 1 then (⟨rc.1.val, by omega⟩, ⟨rc.2.val, by omega⟩)
    else (⟨p - 2 - (k - 1 - rc.1.val), by omega⟩, ⟨p - 1 - (k - 1 - rc.2.val), by omega⟩)
  calc (Finset.univ \ middleBand k p).card
      ≤ Fintype.card (Fin (p - 1) × Fin p) := by
        refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) ?_
        intro rc₁ hrc₁ rc₂ hrc₂ heq
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_middleBand] at hrc₁ hrc₂
        have h1₁ := rc₁.1.isLt; have h2₁ := rc₁.2.isLt
        have h1₂ := rc₂.1.isLt; have h2₂ := rc₂.2.isLt
        have hfst := congrArg (fun x : Fin (p - 1) × Fin p ↦ x.1.val) heq
        have hsnd := congrArg (fun x : Fin (p - 1) × Fin p ↦ x.2.val) heq
        dsimp only [g] at hfst hsnd
        by_cases hc₁ : rc₁.1.val + rc₁.2.val < p - 1 <;>
          by_cases hc₂ : rc₂.1.val + rc₂.2.val < p - 1 <;>
          simp only [hc₁, hc₂, ↓reduceDIte] at hfst hsnd
        · exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)
        · exfalso; omega
        · exfalso; omega
        · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    _ = (p - 1) * p := by simp

/-- Single-family union cardinality bound for `p ≤ k` separated diagonal walk sequences:
`|(⋃ i, diagSupport k (P' i))| ≤ 2 * k * p - p ^ 2`. -/
lemma card_biUnion_diagSupport_le {k p : ℕ} (hpk : p ≤ k)
    (P' : Fin p → DiagWalkSeq k)
    (hspace : ∀ i j : Fin p, i < j → ∀ u ≤ 2 * k - 2, (p : ℤ) - 1 ≤ diagBound k u →
      (P' i).toFun u + 2 ≤ (P' j).toFun u) :
    (Finset.univ.biUnion fun i ↦ diagSupport k (P' i)).card ≤ 2 * k * p - p ^ 2 := by
  by_cases hp0 : p = 0
  · subst hp0; rw [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.card_empty]; omega
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  let U := Finset.univ.biUnion fun i ↦ diagSupport k (P' i)
  have hsplit : U.card = (U ∩ middleBand k p).card + (U \ middleBand k p).card :=
    (Finset.card_inter_add_card_sdiff U (middleBand k p)).symm
  have hmid : (U ∩ middleBand k p).card ≤ p * (2 * k - 2 * p + 1) := by
    have hsub : U ∩ middleBand k p =
        Finset.univ.biUnion fun i ↦ diagSupport k (P' i) ∩ middleBand k p := by
      ext rc; simp only [U, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, hm⟩ ↦ ⟨i, hi, hm⟩, fun ⟨i, hi, hm⟩ ↦ ⟨⟨i, hi⟩, hm⟩⟩
    rw [hsub, Finset.card_biUnion]
    · calc ∑ i : Fin p, (diagSupport k (P' i) ∩ middleBand k p).card
          ≤ ∑ _i : Fin p, (Finset.Icc (p - 1) (2 * k - 1 - p)).card := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine Finset.card_le_card_of_injOn (fun rc ↦ rc.1.val + rc.2.val) ?_ ?_
            · intro rc hrc; simp only [Finset.mem_coe, Finset.mem_inter, mem_middleBand] at hrc
              exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr hrc.2)
            · intro rc₁ hrc₁ rc₂ hrc₂ heq
              simp only [Finset.mem_coe, Finset.mem_inter, mem_diagSupport] at hrc₁ hrc₂
              dsimp only at heq
              have hd : ((rc₁.1.val : ℤ) - rc₁.2.val) = ((rc₂.1.val : ℤ) - rc₂.2.val) := by
                rw [← hrc₁.1, ← hrc₂.1, heq]
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        _ = p * (2 * k - 2 * p + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
              smul_eq_mul]; congr 1; omega
    · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro rc hri hrj; simp only [Finset.mem_inter, mem_diagSupport] at hri hrj
      have h1 := rc.1.isLt; have h2 := rc.2.isLt
      have hB := diagBound_ge_of_mem_middleBand hp hri.2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hsp := hspace i j hlt _ (by omega) hB; omega
      · have hsp := hspace j i hgt _ (by omega) hB; omega
  have hborder : (U \ middleBand k p).card ≤ (p - 1) * p :=
    (Finset.card_le_card (fun _ hrc ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hrc).2⟩)).trans (card_compl_middleBand_le hp hpk)
  have hle_z : (U.card : ℤ) ≤ 2 * k * p - p ^ 2 := by
    have hU : U.card ≤ p * (2 * k - 2 * p + 1) + (p - 1) * p := by omega
    have h1 : (U.card : ℤ) ≤ ((p * (2 * k - 2 * p + 1) + (p - 1) * p : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hU
    push_cast at h1; zify [show 2 * p ≤ 2 * k by omega, show 1 ≤ p from hp] at h1; linarith
  have hsub_nat : p ^ 2 ≤ 2 * k * p := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  zify [hsub_nat]; exact hle_z

end DiagonalWalkSequences

end Combinatorics.Grid
