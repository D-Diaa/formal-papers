module

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Finiteness of the Strong Critical Rate on $\mathbb{Z}$ and $\mathbb{T}^d$

This module proves that the strong (local-survival) critical rate satisfies
$\lambda_c^{(2)}(\mathbb{T}^d, o) \le \lambda_c^{(2)}(\mathbb{Z}, 0) \le 45056 < \infty$
for every $d \ge 2$ using only (under standard Lean axioms) brickwork renormalization, discrete
planar path crossing,
and the Harris–FKG inequality on `ProbabilityTheory.orientedQuadMeasure`:

1. **Planar crossing in $[0, n]^2$**: an open oriented path from $(0, 0)$ to the right edge
   $\{(n, y) \mid y \le n\}$ and an open oriented path from the bottom edge
   $\{(x, 0) \mid x \le n\}$ to $(n, n)$ necessarily intersect (by a discrete intermediate-value
   induction on the $\ell_1$-level), yielding an open oriented path from $(0, 0)$ to $(n, n)$.
   Combining coordinate-swap and anti-diagonal duality symmetries with Harris–FKG gives
   $\mathbb{P}_p^{\mathrm{op}}((0, 0) \to (n, n)) \ge (\theta_{\mathrm{op}}(p) / 2)^2$ for all
   $n \in \mathbb{N}$.
2. **Target-reach brickwork domination**: adapting the `PhaseTransition` brickwork layer induction
   from arbitrary level survival to the single diagonal target $(n, n)$ whose gate is $\{0, 1\}$
   bounds $\mathbb{P}_p^{\mathrm{op}}((0, 0) \to (n, n))$ above by
   $\mathbb{P}_{\mathbb{Z}, \lambda}(0 \in \xi_{(2 n + 1) T}^{\{0\}})$ for all $n \in \mathbb{N}$.
3. **Strong critical finiteness**: for $\lambda \ge 45056$, reverse Fatou's lemma along
   $t_n = (2 n + 1) T \to \infty$ gives $\theta_{\mathbb{Z}}^{\mathrm{loc}}(\lambda, \{0\}, 0) > 0$,
   whence $\lambda_c^{(2)}(\mathbb{Z}, 0) \le 45056 < \infty$. Graph-homomorphism monotonicity
   along `SimpleGraph.intLineToRegularTreeEmbedding` yields
   $\lambda_c^{(2)}(\mathbb{T}^d, o) \le 45056 < \infty$ for all $d \ge 2$.

## Main declarations
* `ProbabilityTheory.orientedQuadMeasure_diag_ge`
* `ProbabilityTheory.contactLocalTheta_intLineGraph_pos_of_le`
* `ProbabilityTheory.contactStrongCritRate_intLineGraph_le`
* `SimpleGraph.Hom.contactLocalTheta_le_of_injective`
* `SimpleGraph.Hom.le_contactStrongCritRate_of_injective`
* `ProbabilityTheory.contactStrongCritRate_regularTreeGraph_le`
* `ProbabilityTheory.contactStrongCritRate_regularTreeGraph_lt_top_of_two_le`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Diagonal crossing lower bound in oriented site percolation -/

section OrientedDiagonalCrossing

/-- Event that $(0, 0)$ reaches the right boundary $\{(n, y) \mid y \le n\}$ of $[0, n]^2$. -/
def orientedBoxRightEvent (n : ℕ) : Set ((ℕ × ℕ) → Bool) :=
  {ω | ∃ y ≤ n, HasOpenOrientedPath ω (0, 0) (n, y)}

/-- Membership in `orientedBoxRightEvent`. -/
@[simp]
theorem mem_orientedBoxRightEvent_iff (n : ℕ) (ω : (ℕ × ℕ) → Bool) :
    ω ∈ orientedBoxRightEvent n ↔ ∃ y ≤ n, HasOpenOrientedPath ω (0, 0) (n, y) := Iff.rfl

/-- Event that $(0, 0)$ reaches the top boundary $\{(x, n) \mid x \le n\}$ of $[0, n]^2$. -/
def orientedBoxTopEvent (n : ℕ) : Set ((ℕ × ℕ) → Bool) :=
  {ω | ∃ x ≤ n, HasOpenOrientedPath ω (0, 0) (x, n)}

/-- Membership in `orientedBoxTopEvent`. -/
@[simp]
theorem mem_orientedBoxTopEvent_iff (n : ℕ) (ω : (ℕ × ℕ) → Bool) :
    ω ∈ orientedBoxTopEvent n ↔ ∃ x ≤ n, HasOpenOrientedPath ω (0, 0) (x, n) := Iff.rfl

/-- Event that the bottom boundary $\{(x, 0) \mid x \le n\}$ reaches $(n, n)$ in $[0, n]^2$. -/
def orientedBoxBottomToDiagEvent (n : ℕ) : Set ((ℕ × ℕ) → Bool) :=
  {ω | ∃ x ≤ n, HasOpenOrientedPath ω (x, 0) (n, n)}

/-- Membership in `orientedBoxBottomToDiagEvent`. -/
@[simp]
theorem mem_orientedBoxBottomToDiagEvent_iff (n : ℕ) (ω : (ℕ × ℕ) → Bool) :
    ω ∈ orientedBoxBottomToDiagEvent n ↔ ∃ x ≤ n, HasOpenOrientedPath ω (x, 0) (n, n) := Iff.rfl

/-- Event that $(0, 0)$ reaches the diagonal site $(n, n)$ by an open oriented path. -/
def orientedDiagEvent (n : ℕ) : Set ((ℕ × ℕ) → Bool) :=
  {ω | HasOpenOrientedPath ω (0, 0) (n, n)}

/-- Membership in `orientedDiagEvent`. -/
@[simp]
theorem mem_orientedDiagEvent_iff (n : ℕ) (ω : (ℕ × ℕ) → Bool) :
    ω ∈ orientedDiagEvent n ↔ HasOpenOrientedPath ω (0, 0) (n, n) := Iff.rfl

private lemma exists_boxBoundary_of_hasOpenOrientedPath {ω : (ℕ × ℕ) → Bool} {n : ℕ}
    {u v : ℕ × ℕ} (h : HasOpenOrientedPath ω u v) (hu1 : u.1 ≤ n) (hu2 : u.2 ≤ n)
    (hv : n ≤ v.1 ∨ n ≤ v.2) :
    ∃ z : ℕ × ℕ, ((z.1 = n ∧ z.2 ≤ n) ∨ (z.1 ≤ n ∧ z.2 = n)) ∧ HasOpenOrientedPath ω u z := by
  induction h with
  | @refl a ha =>
    refine ⟨a, ?_, .refl ha⟩
    rcases hv with h1 | h2
    · exact Or.inl ⟨le_antisymm hu1 h1, hu2⟩
    · exact Or.inr ⟨hu1, le_antisymm hu2 h2⟩
  | @step a w b ha hs hr ih =>
    by_cases ha1 : a.1 = n
    · exact ⟨a, Or.inl ⟨ha1, hu2⟩, .refl ha⟩
    by_cases ha2 : a.2 = n
    · exact ⟨a, Or.inr ⟨hu1, ha2⟩, .refl ha⟩
    have hw1 : w.1 ≤ n := by rcases hs with rfl | rfl <;> omega
    have hw2 : w.2 ≤ n := by rcases hs with rfl | rfl <;> omega
    obtain ⟨z, hz, hp⟩ := ih hw1 hw2 hv
    exact ⟨z, hz, .step ha hs hp⟩

private lemma orientedLevelEvent_two_mul_subset_right_union_top (n : ℕ) :
    orientedLevelEvent (2 * n) ⊆ orientedBoxRightEvent n ∪ orientedBoxTopEvent n := by
  rintro ω ⟨v, hv_path, hv_sum⟩
  have hv_ge : n ≤ v.1 ∨ n ≤ v.2 := by omega
  obtain ⟨z, hz, hp⟩ := exists_boxBoundary_of_hasOpenOrientedPath hv_path (Nat.zero_le n)
    (Nat.zero_le n) hv_ge
  rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · left; exact ⟨z.2, hz2, by rwa [← hz1]⟩
  · right; exact ⟨z.1, hz1, by rwa [← hz2]⟩

private lemma exists_crossing_of_paths_aux {ω : (ℕ × ℕ) → Bool} {n y₁ : ℕ} (hy₁ : y₁ ≤ n)
    {u₁ v₁ u₂ : ℕ × ℕ} (h₁ : HasOpenOrientedPath ω u₁ v₁) (hv₁ : v₁ = (n, y₁))
    (h₂ : HasOpenOrientedPath ω u₂ (n, n)) (hsum : u₁.1 + u₁.2 = u₂.1 + u₂.2)
    (hle : u₁.1 ≤ u₂.1) :
    ∃ z : ℕ × ℕ, HasOpenOrientedPath ω u₁ z ∧ HasOpenOrientedPath ω z (n, n) := by
  induction h₁ generalizing u₂ with
  | @refl a ha =>
    subst hv₁
    have hu₂1 : u₂.1 ≤ n := h₂.le_fst
    have h1eq : u₂.1 = n := le_antisymm hu₂1 hle
    have h2eq : u₂.2 = y₁ := by omega
    have heq : (n, y₁) = u₂ := Prod.ext h1eq.symm h2eq.symm
    exact ⟨(n, y₁), .refl ha, heq ▸ h₂⟩
  | @step a w₁ _ ha hs₁ hr₁ ih =>
    by_cases heq1 : a.1 = u₂.1
    · have heq : a = u₂ := Prod.ext heq1 (by omega)
      exact ⟨a, .refl ha, heq ▸ h₂⟩
    · have hlt : a.1 < u₂.1 := lt_of_le_of_ne hle heq1
      cases h₂ with
      | refl hu₂ =>
        have ha2 : a.2 ≤ y₁ := by
          have := (HasOpenOrientedPath.step ha hs₁ hr₁).le_snd
          rw [hv₁] at this; exact this
        omega
      | @step _ w₂ _ _ hs₂ hr₂ =>
        have hsum' : w₁.1 + w₁.2 = w₂.1 + w₂.2 := by
          have := hs₁.add_eq; have := hs₂.add_eq; omega
        have hle' : w₁.1 ≤ w₂.1 := by
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
        obtain ⟨z, hz1, hz2⟩ := ih hv₁ hr₂ hsum' hle'
        exact ⟨z, .step ha hs₁ hz1, hz2⟩

/-- Discrete planar crossing in $[0, n]^2$: an open path from $(0, 0)$ to the right edge and an
open path from the bottom edge to $(n, n)$ always intersect, yielding an open path from $(0, 0)$
to $(n, n)$. -/
theorem orientedBoxRightEvent_inter_bottomToDiag_subset_diag (n : ℕ) :
    orientedBoxRightEvent n ∩ orientedBoxBottomToDiagEvent n ⊆ orientedDiagEvent n := by
  rintro ω ⟨⟨y₁, hy₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
  obtain ⟨u₁, hu₁_sum, hpre, hsuf⟩ :=
    h₁.exists_prefix_of_add_eq (m := x₂) (by simp) (by simp; omega)
  have hle : u₁.1 ≤ x₂ := by omega
  obtain ⟨z, hz1, hz2⟩ :=
    exists_crossing_of_paths_aux hy₁ hsuf rfl h₂ (by simpa using hu₁_sum) hle
  exact hpre.trans (hz1.trans hz2)

private lemma hasOpenOrientedPath_snoc {ω : (ℕ × ℕ) → Bool} {u w v : ℕ × ℕ} :
    HasOpenOrientedPath ω u w → OrientedQuadStep w v → ω v = true → HasOpenOrientedPath ω u v
  | .refl hu, hs, hv => .step hu hs (.refl hv)
  | .step hu hstep hr, hs, hv => .step hu hstep (hasOpenOrientedPath_snoc hr hs hv)

private lemma measurableSet_hasOpenOrientedPath (u v : ℕ × ℕ) :
    MeasurableSet {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω u v} := by
  rw [show {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω u v} =
      ⋃ (l : List (ℕ × ℕ)) (_ : List.IsChain OrientedQuadStep (u :: l) ∧
        (u :: l).getLast (List.cons_ne_nil u l) = v),
        ({ω | ω u = true} ∩ ⋂ z ∈ l, {ω | ω z = true}) by
    ext ω
    simp only [Set.mem_ofPred_eq, hasOpenOrientedPath_iff_exists_chain, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨l, hu, hl, hc, hlast⟩ ↦ ⟨l, ⟨hc, hlast⟩, hu, hl⟩,
      fun ⟨l, ⟨hc, hlast⟩, hu, hl⟩ ↦ ⟨l, hu, hl, hc, hlast⟩⟩]
  exact MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦
    ((measurableSet_singleton true).preimage (measurable_pi_apply u)).inter <|
      MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply z)

private lemma measurableSet_orientedBoxRightEvent (n : ℕ) :
    MeasurableSet (orientedBoxRightEvent n) := by
  rw [show orientedBoxRightEvent n = ⋃ (y : ℕ) (_ : y ≤ n),
      {ω | HasOpenOrientedPath ω (0, 0) (n, y)} by
    ext ω; simp [orientedBoxRightEvent]]
  exact MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_hasOpenOrientedPath (0, 0) (n, y)

private lemma measurableSet_orientedBoxTopEvent (n : ℕ) :
    MeasurableSet (orientedBoxTopEvent n) := by
  rw [show orientedBoxTopEvent n = ⋃ (x : ℕ) (_ : x ≤ n),
      {ω | HasOpenOrientedPath ω (0, 0) (x, n)} by
    ext ω; simp [orientedBoxTopEvent]]
  exact MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_hasOpenOrientedPath (0, 0) (x, n)

private lemma measurableSet_orientedBoxBottomToDiagEvent (n : ℕ) :
    MeasurableSet (orientedBoxBottomToDiagEvent n) := by
  rw [show orientedBoxBottomToDiagEvent n = ⋃ (x : ℕ) (_ : x ≤ n),
      {ω | HasOpenOrientedPath ω (x, 0) (n, n)} by
    ext ω; simp [orientedBoxBottomToDiagEvent]]
  exact MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_hasOpenOrientedPath (x, 0) (n, n)

private lemma isUpperSet_orientedBoxRightEvent (n : ℕ) :
    IsUpperSet (orientedBoxRightEvent n) := by
  rintro ω₁ ω₂ hle ⟨y, hy, hp⟩
  exact ⟨y, hy, hp.mono hle⟩

private lemma isUpperSet_orientedBoxBottomToDiagEvent (n : ℕ) :
    IsUpperSet (orientedBoxBottomToDiagEvent n) := by
  rintro ω₁ ω₂ hle ⟨x, hx, hp⟩
  exact ⟨x, hx, hp.mono hle⟩

private def boxDualEquiv (n : ℕ) : (ℕ × ℕ) ≃ (ℕ × ℕ) where
  toFun z := if z.1 ≤ n ∧ z.2 ≤ n then (n - z.2, n - z.1) else z
  invFun z := if z.1 ≤ n ∧ z.2 ≤ n then (n - z.2, n - z.1) else z
  left_inv z := by
    dsimp only
    split_ifs with h1 h2
    · exact Prod.ext (by omega) (by omega)
    · exfalso; exact h2 ⟨by omega, by omega⟩
    · rfl
  right_inv z := by
    dsimp only
    split_ifs with h1 h2
    · exact Prod.ext (by omega) (by omega)
    · exfalso; exact h2 ⟨by omega, by omega⟩
    · rfl

private lemma boxDualEquiv_invol (n : ℕ) (z : ℕ × ℕ) :
    boxDualEquiv n (boxDualEquiv n z) = z :=
  (boxDualEquiv n).left_inv z

private lemma hasOpenOrientedPath_swap {ω : (ℕ × ℕ) → Bool} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v) :
    HasOpenOrientedPath (fun z ↦ ω z.swap) u.swap v.swap := by
  induction h with
  | refl hu => exact .refl (by simpa using hu)
  | @step a w _ ha hs _ ih =>
    refine .step (by simpa using ha) ?_ ih
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma hasOpenOrientedPath_boxDual {ω : (ℕ × ℕ) → Bool} {n : ℕ} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v) (hv1 : v.1 ≤ n) (hv2 : v.2 ≤ n) :
    HasOpenOrientedPath (fun z ↦ ω (boxDualEquiv n z)) (boxDualEquiv n v) (boxDualEquiv n u) := by
  induction h with
  | @refl a ha =>
    refine .refl ?_
    rw [boxDualEquiv_invol]; exact ha
  | @step a w b ha hs hr ih =>
    have ha1 : a.1 ≤ n := (HasOpenOrientedPath.step ha hs hr).le_fst.trans hv1
    have ha2 : a.2 ≤ n := (HasOpenOrientedPath.step ha hs hr).le_snd.trans hv2
    have hw1 : w.1 ≤ n := hr.le_fst.trans hv1
    have hw2 : w.2 ≤ n := hr.le_snd.trans hv2
    have hstep' : OrientedQuadStep (boxDualEquiv n w) (boxDualEquiv n a) := by
      simp only [boxDualEquiv, Equiv.coe_fn_mk, hw1, hw2, ha1, ha2, and_self, ↓reduceIte,
        orientedQuadStep_iff]
      rcases hs with rfl | rfl
      · right; exact Prod.ext rfl (by omega)
      · left; exact Prod.ext (by omega) rfl
    refine hasOpenOrientedPath_snoc (ih hv1 hv2) hstep' ?_
    rw [boxDualEquiv_invol]; exact ha

private lemma measurePreserving_piCongrLeft_orientedQuad (p : unitInterval)
    (e : (ℕ × ℕ) ≃ (ℕ × ℕ)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) e)
      (orientedQuadMeasure p) (orientedQuadMeasure p) := by
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) e).measurable, ?_⟩
  rw [orientedQuadMeasure_def, bernoulliHomMeasure_def]
  exact map_piCongrLeft_bernoulliProdMeasure (fun _ : ℕ × ℕ ↦ p) e

private lemma orientedQuadMeasure_real_top_eq_right (p : unitInterval) (n : ℕ) :
    (orientedQuadMeasure p).real (orientedBoxTopEvent n) =
      (orientedQuadMeasure p).real (orientedBoxRightEvent n) := by
  let e := Equiv.prodComm ℕ ℕ
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) e
  have hmp := measurePreserving_piCongrLeft_orientedQuad p e
  have hpre : Φ ⁻¹' orientedBoxRightEvent n = orientedBoxTopEvent n := by
    ext ω
    simp only [Set.mem_preimage, orientedBoxRightEvent, orientedBoxTopEvent, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hp⟩ ↦ ⟨y, hy, ?_⟩, fun ⟨x, hx, hp⟩ ↦ ⟨x, hx, ?_⟩⟩
    · have hsw := hasOpenOrientedPath_swap hp
      refine hsw.mono (fun z ↦ ?_)
      simp only [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
        e, Equiv.prodComm_symm, Equiv.coe_prodComm, Prod.swap_swap, le_refl]
    · have hsw := hasOpenOrientedPath_swap hp
      refine hsw.mono (fun z ↦ ?_)
      simp only [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
        e, Equiv.prodComm_symm, Equiv.coe_prodComm, le_refl]
  rw [measureReal_def, measureReal_def, ← hpre,
    hmp.measure_preimage (measurableSet_orientedBoxRightEvent n).nullMeasurableSet]

private lemma orientedQuadMeasure_real_bottomToDiag_eq_right (p : unitInterval) (n : ℕ) :
    (orientedQuadMeasure p).real (orientedBoxBottomToDiagEvent n) =
      (orientedQuadMeasure p).real (orientedBoxRightEvent n) := by
  let e := boxDualEquiv n
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) e
  have hmp := measurePreserving_piCongrLeft_orientedQuad p e
  have hΦ_eval (ω : (ℕ × ℕ) → Bool) (z : ℕ × ℕ) : Φ ω z = ω (boxDualEquiv n z) := by
    have h := Equiv.piCongrLeft_apply_apply (fun _ : ℕ × ℕ ↦ Bool) e ω (e z)
    change Φ ω (boxDualEquiv n (boxDualEquiv n z)) = ω (boxDualEquiv n z) at h
    rwa [boxDualEquiv_invol] at h
  have hpre : Φ ⁻¹' orientedBoxRightEvent n = orientedBoxBottomToDiagEvent n := by
    ext ω
    simp only [Set.mem_preimage, orientedBoxRightEvent, orientedBoxBottomToDiagEvent,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hp⟩ ↦ ⟨n - y, Nat.sub_le n y, ?_⟩,
      fun ⟨x, hx, hp⟩ ↦ ⟨n - x, Nat.sub_le n x, ?_⟩⟩
    · have hd := hasOpenOrientedPath_boxDual hp le_rfl hy
      have h0 : boxDualEquiv n (0, 0) = (n, n) := by simp [boxDualEquiv]
      have h1 : boxDualEquiv n (n, y) = (n - y, 0) := by simp [boxDualEquiv, hy]
      rw [h0, h1] at hd
      refine hd.mono (fun z ↦ ?_)
      rw [hΦ_eval ω (boxDualEquiv n z), boxDualEquiv_invol]
    · have hd := hasOpenOrientedPath_boxDual hp le_rfl le_rfl
      have h0 : boxDualEquiv n (n, n) = (0, 0) := by simp [boxDualEquiv]
      have h1 : boxDualEquiv n (x, 0) = (n, n - x) := by simp [boxDualEquiv, hx]
      rw [h0, h1] at hd
      refine hd.mono (fun z ↦ ?_)
      rw [hΦ_eval ω z]
  rw [measureReal_def, measureReal_def, ← hpre,
    hmp.measure_preimage (measurableSet_orientedBoxRightEvent n).nullMeasurableSet]

/-- Uniform diagonal reachability lower bound in oriented site percolation:
$\mathbb{P}_p^{\mathrm{op}}((0, 0) \to (n, n)) \ge (\theta_{\mathrm{op}}(p) / 2)^2$ for every
$n \in \mathbb{N}$. -/
theorem orientedQuadMeasure_diag_ge (p : unitInterval) (n : ℕ) :
    (orientedTheta p / 2) ^ 2 ≤ (orientedQuadMeasure p).real (orientedDiagEvent n) := by
  have hθ_le_lvl : orientedTheta p ≤ (orientedQuadMeasure p).real (orientedLevelEvent (2 * n)) := by
    rw [orientedTheta_def]
    exact measureReal_mono (orientedInfEvent_eq_iInter ▸ Set.iInter_subset _ (2 * n))
  have hlvl_le : (orientedQuadMeasure p).real (orientedLevelEvent (2 * n)) ≤
      2 * (orientedQuadMeasure p).real (orientedBoxRightEvent n) := by
    have h1 := measureReal_mono (μ := orientedQuadMeasure p)
      (orientedLevelEvent_two_mul_subset_right_union_top n)
    have h2 := measureReal_union_le (μ := orientedQuadMeasure p)
      (orientedBoxRightEvent n) (orientedBoxTopEvent n)
    rw [orientedQuadMeasure_real_top_eq_right p n] at h2
    linarith
  have hright_ge : orientedTheta p / 2 ≤
      (orientedQuadMeasure p).real (orientedBoxRightEvent n) := by linarith
  have hθ_nn : 0 ≤ orientedTheta p / 2 := by
    rw [orientedTheta_def]; exact div_nonneg measureReal_nonneg (by norm_num)
  have hfkg : (orientedQuadMeasure p).real (orientedBoxRightEvent n) *
        (orientedQuadMeasure p).real (orientedBoxBottomToDiagEvent n) ≤
      (orientedQuadMeasure p).real (orientedBoxRightEvent n ∩ orientedBoxBottomToDiagEvent n) := by
    rw [orientedQuadMeasure_def, bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ : ℕ × ℕ ↦ p)
      (isUpperSet_orientedBoxRightEvent n) (isUpperSet_orientedBoxBottomToDiagEvent n)
      (measurableSet_orientedBoxRightEvent n) (measurableSet_orientedBoxBottomToDiagEvent n)
  rw [orientedQuadMeasure_real_bottomToDiag_eq_right p n] at hfkg
  have hsq : (orientedTheta p / 2) ^ 2 ≤
      (orientedQuadMeasure p).real (orientedBoxRightEvent n) *
        (orientedQuadMeasure p).real (orientedBoxRightEvent n) := by
    rw [sq]; exact mul_le_mul hright_ge hright_ge hθ_nn measureReal_nonneg
  exact (hsq.trans hfkg).trans (measureReal_mono
    (orientedBoxRightEvent_inter_bottomToDiag_subset_diag n))

end OrientedDiagonalCrossing

/-! ### Target-reach brickwork domination on `SimpleGraph.intLineGraph` -/

section BrickworkTargetDomination

/-- Event that some site $u \in U$ reaches the target site $z \in \mathbb{N}^2$ by an open
oriented path. -/
def orientedTargetReachEvent (z : ℕ × ℕ) (U : Finset (ℕ × ℕ)) : Set ((ℕ × ℕ) → Bool) :=
  {ω | ∃ u ∈ U, HasOpenOrientedPath ω u z}

/-- Membership in `orientedTargetReachEvent`. -/
@[simp]
theorem mem_orientedTargetReachEvent_iff (z : ℕ × ℕ) (U : Finset (ℕ × ℕ))
    (ω : (ℕ × ℕ) → Bool) :
    ω ∈ orientedTargetReachEvent z U ↔ ∃ u ∈ U, HasOpenOrientedPath ω u z := Iff.rfl

/-- Probability of `orientedTargetReachEvent z U` under `orientedQuadMeasure p`. -/
def orientedTargetReachProb (p : unitInterval) (z : ℕ × ℕ) (U : Finset (ℕ × ℕ)) : ℝ :=
  (orientedQuadMeasure p).real (orientedTargetReachEvent z U)

/-- `orientedTargetReachProb` is zero for the empty starting set. -/
@[simp]
theorem orientedTargetReachProb_empty (p : unitInterval) (z : ℕ × ℕ) :
    orientedTargetReachProb p z ∅ = 0 := by
  simp [orientedTargetReachProb, orientedTargetReachEvent]

private lemma orientedTargetReachProb_mono (p : unitInterval) (z : ℕ × ℕ) {U₁ U₂ : Finset (ℕ × ℕ)}
    (hU : U₁ ⊆ U₂) : orientedTargetReachProb p z U₁ ≤ orientedTargetReachProb p z U₂ :=
  measureReal_mono fun _ ⟨u, hu, hp⟩ ↦ ⟨u, hU hu, hp⟩

private lemma measurableSet_orientedTargetReachEvent (z : ℕ × ℕ) (U : Finset (ℕ × ℕ)) :
    MeasurableSet (orientedTargetReachEvent z U) := by
  rw [show orientedTargetReachEvent z U = ⋃ u ∈ U, {ω | HasOpenOrientedPath ω u z} by
    ext ω; simp [orientedTargetReachEvent]]
  exact MeasurableSet.biUnion U.countable_toSet fun u _ ↦ measurableSet_hasOpenOrientedPath u z

private lemma bernoulliHomMeasure_real_disintegrate_set' {ι : Type*} (p : unitInterval) (S : Set ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) :
    (bernoulliHomMeasure ι p).real A = ∫ σ, (bernoulliHomMeasure (Sᶜ : Set ι) p).real
      {τ | (splitSetMeasurableEquiv S).symm (σ, τ) ∈ A} ∂bernoulliHomMeasure S p := by
  have hmp := (measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) S).symm
  have hA' := (splitSetMeasurableEquiv S).symm.measurable hA
  let f : (S → Bool) × ((Sᶜ : Set ι) → Bool) → ℝ :=
    ((splitSetMeasurableEquiv S).symm ⁻¹' A).indicator fun _ ↦ (1 : ℝ)
  rw [← integral_indicator_one hA, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    bernoulliHomMeasure_def, ← hmp.integral_comp' (g := A.indicator 1),
    show (fun z ↦ A.indicator (1 : (ι → Bool) → ℝ) ((splitSetMeasurableEquiv S).symm z)) = f by
      ext z; dsimp only [f]; by_cases hz : (splitSetMeasurableEquiv S).symm z ∈ A <;> simp [hz],
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hA')]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  have hsec : MeasurableSet {τ : (Sᶜ : Set ι) → Bool |
      (splitSetMeasurableEquiv S).symm (σ, τ) ∈ A} :=
    hA'.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one hsec]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    dsimp only [f]; by_cases h : (splitSetMeasurableEquiv S).symm (σ, τ) ∈ A <;> simp [h])

private lemma orientedTargetReachProb_base (p : unitInterval) (z : ℕ × ℕ) {N : ℕ}
    (hN : z.1 + z.2 = N) {U : Finset (ℕ × ℕ)} (hU : U ⊆ orientedLevelFinset N) :
    orientedTargetReachProb p z U =
      ∫ σ, (if ∃ u : orientedLevelFinset N, u.1 ∈ U ∧ u.1 = z ∧ σ u = true
        then (1 : ℝ) else 0) ∂bernoulliHomMeasure (orientedLevelFinset N) p := by
  let S : Set (ℕ × ℕ) := (orientedLevelFinset N : Set (ℕ × ℕ))
  rw [orientedTargetReachProb, orientedQuadMeasure_def,
    bernoulliHomMeasure_real_disintegrate_set' p S (measurableSet_orientedTargetReachEvent z U)]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  by_cases hex : ∃ u : orientedLevelFinset N, u.1 ∈ U ∧ u.1 = z ∧ σ u = true
  · rw [show {τ : (Sᶜ : Set (ℕ × ℕ)) → Bool |
        (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedTargetReachEvent z U} = Set.univ from
      Set.eq_univ_of_forall fun τ ↦ by
        obtain ⟨u, huU, rfl, hσu⟩ := hex
        exact ⟨u.1, huU, .refl (by
          rw [splitSetMeasurableEquiv_symm_apply_of_mem S (σ, τ) u.2]; exact hσu)⟩,
      probReal_univ]
    simp [hex]
  · rw [show {τ : (Sᶜ : Set (ℕ × ℕ)) → Bool |
        (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedTargetReachEvent z U} = ∅ from
      Set.eq_empty_of_forall_notMem fun τ ⟨u, huU, hp⟩ ↦ by
        have huS := hU huU
        have huN := mem_orientedLevelFinset_iff.mp huS
        cases hp with
        | @refl _ htrue =>
          rw [splitSetMeasurableEquiv_symm_apply_of_mem S (σ, τ) huS] at htrue
          exact hex ⟨⟨z, huS⟩, huU, rfl, htrue⟩
        | step _ hs hr =>
          have := hs.add_eq; have := Nat.add_le_add hr.le_fst hr.le_snd; omega,
      measureReal_empty]
    simp [hex]

private lemma hasOpenOrientedPath_congr_of_level {ω ω' : (ℕ × ℕ) → Bool} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v)
    (heq : ∀ w, u.1 + u.2 ≤ w.1 + w.2 → w.1 + w.2 ≤ v.1 + v.2 → ω w = ω' w) :
    HasOpenOrientedPath ω' u v := by
  induction h with
  | refl hu => exact .refl ((heq _ le_rfl le_rfl) ▸ hu)
  | @step a _ _ ha hs hr ih =>
    have := Nat.add_le_add hr.le_fst hr.le_snd
    have := hs.add_eq
    exact .step ((heq a le_rfl (by omega)) ▸ ha) hs (ih fun w _ hw₂ ↦ heq w (by omega) hw₂)

private lemma orientedTargetReachProb_succ (p : unitInterval) {m : ℕ} {z : ℕ × ℕ}
    (hmz : m < z.1 + z.2) {U : Finset (ℕ × ℕ)} (hU : U ⊆ orientedLevelFinset m) :
    orientedTargetReachProb p z U = ∫ σ, orientedTargetReachProb p z
      ((orientedLevelFinset (m + 1)).filter fun w' ↦
        ∃ u : orientedLevelFinset m, u.1 ∈ U ∧ σ u = true ∧ OrientedQuadStep u.1 w')
      ∂bernoulliHomMeasure (orientedLevelFinset m) p := by
  let S : Set (ℕ × ℕ) := (orientedLevelFinset m : Set (ℕ × ℕ))
  rw [orientedTargetReachProb, orientedQuadMeasure_def,
    bernoulliHomMeasure_real_disintegrate_set' p S (measurableSet_orientedTargetReachEvent z U)]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  let U' : Finset (ℕ × ℕ) := (orientedLevelFinset (m + 1)).filter fun w' ↦
    ∃ u : orientedLevelFinset m, u.1 ∈ U ∧ σ u = true ∧ OrientedQuadStep u.1 w'
  have hpre : Set.domRestrict (Sᶜ : Set (ℕ × ℕ)) ⁻¹'
      {τ : (Sᶜ : Set (ℕ × ℕ)) → Bool |
        (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedTargetReachEvent z U} =
      orientedTargetReachEvent z U' := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, orientedTargetReachEvent]
    refine ⟨fun ⟨u, huU, hp⟩ ↦ ?_, fun ⟨w', hw'U', hp'⟩ ↦ ?_⟩
    · have huS := hU huU
      have hum := mem_orientedLevelFinset_iff.mp huS
      cases hp with
      | refl _ => omega
      | @step _ w' _ ha hs hr =>
        have hw'm : w'.1 + w'.2 = m + 1 := by have := hs.add_eq; omega
        rw [splitSetMeasurableEquiv_symm_apply_of_mem S (σ, _) huS] at ha
        refine ⟨w', Finset.mem_filter.mpr
          ⟨mem_orientedLevelFinset_iff.mpr hw'm, ⟨u, huS⟩, huU, ha, hs⟩,
          hasOpenOrientedPath_congr_of_level hr fun x hx1 _ ↦ ?_⟩
        have hxS : x ∉ S := fun hx ↦ by
          have := mem_orientedLevelFinset_iff.mp hx; omega
        exact splitSetMeasurableEquiv_symm_apply_of_notMem S
          (σ, Set.domRestrict (Sᶜ : Set (ℕ × ℕ)) ω') hxS
    · obtain ⟨hw'm, ⟨u, huS⟩, huU, hσu, hstep⟩ := Finset.mem_filter.mp hw'U'
      have hw'm' := mem_orientedLevelFinset_iff.mp hw'm
      refine ⟨u, huU, .step (by
          rw [splitSetMeasurableEquiv_symm_apply_of_mem S (σ, _) huS]; exact hσu)
        hstep (hasOpenOrientedPath_congr_of_level hp' fun x hx1 _ ↦ ?_)⟩
      have hxS : x ∉ S := fun hx ↦ by
        have := mem_orientedLevelFinset_iff.mp hx; omega
      exact (splitSetMeasurableEquiv_symm_apply_of_notMem S
        (σ, Set.domRestrict (Sᶜ : Set (ℕ × ℕ)) ω') hxS).symm
  have hmp_res : MeasurePreserving (Set.domRestrict (Sᶜ : Set (ℕ × ℕ)))
      (bernoulliHomMeasure (ℕ × ℕ) p) (bernoulliHomMeasure (Sᶜ : Set (ℕ × ℕ)) p) := by
    refine ⟨measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1, ?_⟩
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_domRestrict_bernoulliProdMeasure (fun _ : ℕ × ℕ ↦ p) (Sᶜ : Set (ℕ × ℕ))
  have hsec_meas : MeasurableSet {τ : (Sᶜ : Set (ℕ × ℕ)) → Bool |
      (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedTargetReachEvent z U} :=
    ((splitSetMeasurableEquiv S).symm.measurable
      (measurableSet_orientedTargetReachEvent z U)).preimage
      (measurable_const.prodMk measurable_id)
  rw [orientedTargetReachProb, orientedQuadMeasure_def, measureReal_def, measureReal_def,
    ← hpre, hmp_res.measure_preimage hsec_meas.nullMeasurableSet]

private def targetGateFullConfig {V ι : Type*} {B : ι → Set V} (u₀ v₀ : ∀ i, B i)
    (η : Finset V) (i : ι) : Bool :=
  @decide ((u₀ i).1 ∈ η ∧ (v₀ i).1 ∈ η) (Classical.propDecidable _)

private def targetGateSuccessProb {V ι : Type*} (H : SimpleGraph V) (rate T : ℝ)
    (hT : 0 ≤ T) (B : ι → Set V) [∀ i, Fintype (B i)] (u₀ v₀ : ∀ i, B i) (ξ : Finset V)
    (i : ι) : unitInterval :=
  ⟨contactSemigroup (H.induce (B i)) rate T (bothInfectedObs (u₀ i) (v₀ i))
    (restrictFinset (B i) ξ),
   contactSemigroup_nonneg (H.induce (B i)) rate hT
     (fun η ↦ by
       rw [bothInfectedObs_eq_indicator]
       exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) η) _,
   (contactSemigroup_mono_fun (H.induce (B i)) rate hT
     (fun η ↦ by
       rw [bothInfectedObs_eq_indicator]
       exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) η) _).trans_eq
     (congrFun (contactSemigroup_const (H.induce (B i)) rate T 1) _)⟩

private theorem contactSemigroup_targetGate_bernoulli
    {V ι : Type*} [Fintype V] [Finite ι] (H : SimpleGraph V) (rate T : ℝ) (hT : 0 ≤ T)
    (B : ι → Set V) [∀ i, Fintype (B i)] (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hedge : ∀ ⦃u v : V⦄, H.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (u₀ v₀ : ∀ i, B i) (Φ : (ι → Bool) → ℝ) (ξ : Finset V) :
    contactSemigroup H rate T (fun η ↦ Φ (targetGateFullConfig u₀ v₀ η)) ξ =
      ∫ ω, Φ ω ∂bernoulliProdMeasure (targetGateSuccessProb H rate T hT B u₀ v₀ ξ) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let q := targetGateSuccessProb H rate T hT B u₀ v₀ ξ
  let g := targetGateFullConfig u₀ v₀
  let factor (ω : ι → Bool) (i : ι) (ζ : Finset (B i)) : ℝ :=
    if ω i then bothInfectedObs (u₀ i) (v₀ i) ζ else 1 - bothInfectedObs (u₀ i) (v₀ i) ζ
  have hfactor (ω : ι → Bool) (η : Finset V) :
      (∏ i : ι, factor ω i (restrictFinset (B i) η)) = if ω = g η then 1 else 0 := by
    by_cases hω : ω = g η
    · subst hω; simp only [↓reduceIte]; refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : (u₀ i).1 ∈ η ∧ (v₀ i).1 ∈ η
      · have hmem : u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η := by simp [hi]
        simp [g, targetGateFullConfig, hi, factor, bothInfectedObs_eq_one_iff.mpr hmem]
      · have hnmem : ¬ (u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η) := by
          simpa using hi
        simp [g, targetGateFullConfig, hi, factor, bothInfectedObs_eq_zero_iff.mpr hnmem]
    · simp only [hω, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, ω i ≠ g η i := by
        by_contra hall; push Not at hall; exact hω (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hωi : ω i
      · have hgtrue : g η i = true := by cases hgi : g η i <;> simp_all
        have hmem : u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η := by
          simpa [g, targetGateFullConfig] using hgtrue
        simp [factor, hωi, bothInfectedObs_eq_one_iff.mpr hmem]
      · have hgfalse : g η i = false := by cases hgi : g η i <;> simp_all
        have hnmem : ¬ (u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η) := by
          simpa [g, targetGateFullConfig] using hgfalse
        simp [factor, hωi, bothInfectedObs_eq_zero_iff.mpr hnmem]
  have hexpand : (fun η : Finset V ↦ Φ (g η)) =
      ∑ ω : ι → Bool, Φ ω • fun η : Finset V ↦ ∏ i : ι, factor ω i (restrictFinset (B i) η) := by
    ext η; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfactor]; simp
  change contactSemigroup H rate T (fun η ↦ Φ (g η)) ξ = ∫ ω, Φ ω ∂bernoulliProdMeasure q
  rw [hexpand, contactSemigroup_def, _root_.map_sum, Finset.sum_apply,
    integral_bernoulliProdMeasure_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def,
    contactSemigroup_prod_blocks H rate B hdisj hedge (factor ω) T ξ, mul_comm (Φ ω)]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hωi : ω i
  · dsimp only [factor]; simp only [hωi, Bool.false_eq_true, ↓reduceIte]
    change contactSemigroup (H.induce (B i)) rate T
      ((fun _ ↦ (1 : ℝ)) - bothInfectedObs (u₀ i) (v₀ i)) (restrictFinset (B i) ξ) = 1 - (q i : ℝ)
    rw [contactSemigroup_def, map_sub, Pi.sub_apply, jumpSemigroup_const, ← contactSemigroup_def]
    rfl
  · dsimp only [factor]; simp only [hωi, ↓reduceIte]; rfl

private theorem le_integral_bernoulliProdMeasure_of_active'
    {ι : Type*} [Finite ι] (p : unitInterval) (q : ι → unitInterval)
    (P : ι → Prop) [DecidablePred P]
    (hq : ∀ i : ι, P i → p ≤ q i) {Φ : (ι → Bool) → ℝ} (hΦ_mono : Monotone Φ)
    (hΦ_inv : ∀ σ : ι → Bool, Φ (fun i ↦ if P i then σ i else true) = Φ σ) :
    ∫ σ, Φ σ ∂bernoulliHomMeasure ι p ≤ ∫ ω, Φ ω ∂bernoulliProdMeasure q := by
  let lift (σ : ι → Bool) (i : ι) : Bool := if P i then σ i else true
  let q' (i : ι) : unitInterval := if P i then q i else 1
  have hmap : (bernoulliProdMeasure q).map lift = bernoulliProdMeasure q' := by
    let g (i : ι) (b : Bool) : Bool := if P i then b else true
    have hg (i : ι) : Measurable (g i) := measurable_of_countable _
    rw [show lift = fun ω i ↦ g i (ω i) from rfl, bernoulliProdMeasure_def,
      bernoulliProdMeasure_def, Measure.infinitePi_map_pi _ hg]
    congr 1 with i
    rw [map_bernoulliMeasure' true false (hg i) (q i)]
    by_cases hi : P i <;> [simp [g, q', hi]; simp [g, q', hi, bernoulliMeasure_def]]
  have hpq' : (fun _ : ι ↦ p) ≤ q' := fun i ↦ by
    by_cases hi : P i
    · simpa [q', hi] using hq i hi
    · simp only [q', hi, ↓reduceIte]; exact Subtype.mk_le_mk.mpr p.2.2
  have hmono := integral_bernoulliProdMeasure_mono hpq' hΦ_mono
    Integrable.of_finite Integrable.of_finite
  rw [← bernoulliHomMeasure_def] at hmono
  refine hmono.trans_eq ?_
  rw [← hmap, integral_map (measurable_of_countable lift).aemeasurable
    Integrable.of_finite.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun σ ↦ hΦ_inv σ)

private def zeroMemObs (M : ℕ) (η : Finset ↥(brickworkWindow M : Set ℤ)) : ℝ :=
  if (⟨0, zero_mem_brickworkWindow M⟩ : ↥(brickworkWindow M : Set ℤ)) ∈ η then 1 else 0

private lemma zeroMemObs_mono (M : ℕ) : Monotone (zeroMemObs M) := fun η₁ η₂ h₁₂ ↦ by
  dsimp only [zeroMemObs]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h₁₂ h1)).elim
  · norm_num
  · exact le_rfl

private def activeGatesOnWindow' (M m : ℕ)
    (ξ : Finset ↥(brickworkWindow M : Set ℤ)) : Finset (ℕ × ℕ) :=
  (orientedLevelFinset m).filter fun z ↦ ∃ w ∈ ξ, w.1 ∈ brickworkGate z

private def brickworkDiagObs (p : unitInterval) (n m : ℕ)
    (ξ : Finset ↥(brickworkWindow (2 * n + 1) : Set ℤ)) : ℝ :=
  if m < 2 * n + 1 then orientedTargetReachProb p (n, n) (activeGatesOnWindow' (2 * n + 1) m ξ)
  else zeroMemObs (2 * n + 1) ξ

private lemma brickworkDiagObs_mono (p : unitInterval) (n m : ℕ) :
    Monotone (brickworkDiagObs p n m) := fun ξ₁ ξ₂ h₁₂ ↦ by
  dsimp only [brickworkDiagObs]
  split_ifs with hm
  · refine orientedTargetReachProb_mono p (n, n) fun z hz ↦ ?_
    obtain ⟨hzm, w, hw, hwg⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzm, w, h₁₂ hw, hwg⟩
  · exact zeroMemObs_mono (2 * n + 1) h₁₂

private def brickworkMatchingGraph' (M m : ℕ) : SimpleGraph ↥(brickworkWindow M : Set ℤ) where
  Adj a b := a ≠ b ∧ ∃ z ∈ orientedLevelFinset m, a.1 ∈ brickworkGate z ∧ b.1 ∈ brickworkGate z
  symm := ⟨fun _ _ ⟨hne, z, hz, ha, hb⟩ ↦ ⟨hne.symm, z, hz, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma brickworkMatchingGraph'_le_induce {M m : ℕ} :
    brickworkMatchingGraph' M m ≤ intLineGraph.induce (brickworkWindow M : Set ℤ) := by
  intro a b ⟨hne, z, _, ha, hb⟩
  have hval_ne : a.1 ≠ b.1 := fun heq ↦ hne (Subtype.ext heq)
  change intLineGraph.Adj a.1 b.1
  rw [intLineGraph_adj]
  rcases mem_brickworkGate_iff.mp ha with ha' | ha' <;>
    rcases mem_brickworkGate_iff.mp hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hval_ne
  · rw [show a.1 - b.1 = -1 by omega]; norm_num
  · rw [show a.1 - b.1 = 1 by omega]; norm_num
  · exact absurd (ha'.trans hb'.symm) hval_ne

private lemma brickworkDiagObs_step_le
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    {n m : ℕ} (hm : m < 2 * n + 1)
    (ξ : Finset ↥(brickworkWindow (2 * n + 1) : Set ℤ)) :
    let : Fintype ↥(brickworkWindow (2 * n + 1) : Set ℤ) :=
      (brickworkWindow (2 * n + 1)).fintypeCoeSort
    let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
    brickworkDiagObs p n m ξ ≤
      contactSemigroup (intLineGraph.induce (brickworkWindow (2 * n + 1) : Set ℤ)) rate T
        (brickworkDiagObs p n (m + 1)) ξ := by
  classical
  let M := 2 * n + 1
  let : Fintype ↥(brickworkWindow M : Set ℤ) := (brickworkWindow M).fintypeCoeSort
  let W := ↥(brickworkWindow M : Set ℤ)
  let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
  let ι := ↥(orientedLevelFinset m : Set (ℕ × ℕ))
  let : Fintype ι := (orientedLevelFinset m).fintypeCoeSort
  let B (i : ι) : Set W := {w : W | w.1 ∈ brickworkGate i.1}
  let H := brickworkMatchingGraph' M m
  have hdisj : Pairwise fun i j : ι ↦ Disjoint (B i) (B j) := fun i j hij ↦
    Set.disjoint_left.mpr fun w hwi hwj ↦ Finset.disjoint_left.mp
      (pairwiseDisjoint_brickworkGate m i.2 j.2 (Subtype.coe_ne_coe.mpr hij)) hwi hwj
  have hedge : ∀ ⦃u v : W⦄, H.Adj u v → ∃ i : ι, u ∈ B i ∧ v ∈ B i :=
    fun _ _ ⟨_, z, hz, hu, hv⟩ ↦ ⟨⟨z, hz⟩, hu, hv⟩
  have hu_mem (i : ι) : ((i.1.1 : ℤ) - i.1.2) ∈ brickworkWindow M :=
    brickworkGate_subset_brickworkWindow ((mem_orientedLevelFinset_iff.mp i.2).le.trans hm.le)
      (mem_brickworkGate_iff.mpr (Or.inl rfl))
  have hv_mem (i : ι) : ((i.1.1 : ℤ) - i.1.2 + 1) ∈ brickworkWindow M :=
    brickworkGate_subset_brickworkWindow ((mem_orientedLevelFinset_iff.mp i.2).le.trans hm.le)
      (mem_brickworkGate_iff.mpr (Or.inr rfl))
  let u₀ (i : ι) : B i := ⟨⟨(i.1.1 : ℤ) - i.1.2, hu_mem i⟩, mem_brickworkGate_iff.mpr (Or.inl rfl)⟩
  let v₀ (i : ι) : B i :=
    ⟨⟨(i.1.1 : ℤ) - i.1.2 + 1, hv_mem i⟩, mem_brickworkGate_iff.mpr (Or.inr rfl)⟩
  have hadj_B (i : ι) : (H.induce (B i)).Adj (u₀ i) (v₀ i) := by
    change H.Adj (u₀ i).1 (v₀ i).1
    refine ⟨fun h ↦ ?_, i.1, i.2, (u₀ i).2, (v₀ i).2⟩
    have hv : ((u₀ i).1 : ℤ) = ((v₀ i).1 : ℤ) := congrArg Subtype.val h
    dsimp only [u₀, v₀] at hv; omega
  let U := activeGatesOnWindow' M m ξ
  have hU_sub : U ⊆ orientedLevelFinset m := Finset.filter_subset _ _
  let q := targetGateSuccessProb H rate T hT.le B u₀ v₀ ξ
  have hq_active (i : ι) (hi : i.1 ∈ U) : p ≤ q i := by
    obtain ⟨_, w, hwξ, hwg⟩ := Finset.mem_filter.mp hi
    have hmem : u₀ i ∈ restrictFinset (B i) ξ ∨ v₀ i ∈ restrictFinset (B i) ξ := by
      rcases mem_brickworkGate_iff.mp hwg with hw1 | hw2
      · refine Or.inl (mem_restrictFinset.mpr ?_)
        have heq : (u₀ i).1 = w := Subtype.ext hw1.symm
        exact heq ▸ hwξ
      · refine Or.inr (mem_restrictFinset.mpr ?_)
        have heq : (v₀ i).1 = w := Subtype.ext hw2.symm
        exact heq ▸ hwξ
    exact Subtype.mk_le_mk.mpr (le_contactSemigroup_bothInfectedObs (hadj_B i) hrate hT.le hmem)
  suffices hH : brickworkDiagObs p n m ξ ≤
      contactSemigroup H rate T (brickworkDiagObs p n (m + 1)) ξ from
    hH.trans (contactSemigroup_le_of_le (brickworkDiagObs_mono p n (m + 1))
      brickworkMatchingGraph'_le_induce le_rfl hT.le ξ)
  have hf_m : brickworkDiagObs p n m ξ = orientedTargetReachProb p (n, n) U := by
    simp [brickworkDiagObs, hm, U, M]
  by_cases hm_lt : m < 2 * n
  · let Φ (σ : ι → Bool) : ℝ := orientedTargetReachProb p (n, n)
      ((orientedLevelFinset (m + 1)).filter fun z' ↦
        ∃ u : ι, u.1 ∈ U ∧ σ u = true ∧ OrientedQuadStep u.1 z')
    have hΦ_mono : Monotone Φ := fun σ₁ σ₂ h₁₂ ↦
      orientedTargetReachProb_mono p (n, n) fun z' hz' ↦ by
        obtain ⟨hz'm, u, huU, hσ₁, hstep⟩ := Finset.mem_filter.mp hz'
        exact Finset.mem_filter.mpr ⟨hz'm, u, huU, Bool.le_iff_imp.mp (h₁₂ u) hσ₁, hstep⟩
    have hΦ_inv (σ : ι → Bool) : Φ (fun i ↦ if i.1 ∈ U then σ i else true) = Φ σ := by
      dsimp only [Φ]; congr 1; ext z'
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun huU ↦ by simp [huU]
    have hpt (η : Finset W) :
        Φ (targetGateFullConfig u₀ v₀ η) ≤ brickworkDiagObs p n (m + 1) η := by
      have hm1 : m + 1 < 2 * n + 1 := by omega
      simp only [Φ, brickworkDiagObs, hm1, ↓reduceIte]
      refine orientedTargetReachProb_mono p (n, n) fun z' hz' ↦ ?_
      obtain ⟨hz'm, u, _, hgate, hstep⟩ := Finset.mem_filter.mp hz'
      have ⟨huη, hvη⟩ : (u₀ u).1 ∈ η ∧ (v₀ u).1 ∈ η := by
        simpa [targetGateFullConfig] using hgate
      obtain ⟨k, hk_inter⟩ := nonempty_brickworkGate_inter_of_step hstep
      obtain ⟨hku, hkz'⟩ := Finset.mem_inter.mp hk_inter
      refine Finset.mem_filter.mpr ⟨hz'm, ?_⟩
      rcases mem_brickworkGate_iff.mp hku with rfl | rfl
      · exact ⟨(u₀ u).1, huη, hkz'⟩
      · exact ⟨(v₀ u).1, hvη, hkz'⟩
    rw [hf_m, orientedTargetReachProb_succ p (z := (n, n)) (by omega) hU_sub]
    exact (le_integral_bernoulliProdMeasure_of_active' p q (fun i : ι ↦ i.1 ∈ U) hq_active
      hΦ_mono hΦ_inv).trans ((contactSemigroup_targetGate_bernoulli H rate T hT.le B hdisj hedge
        u₀ v₀ Φ ξ).symm.trans_le (contactSemigroup_mono_fun H rate hT.le hpt ξ))
  · have hm_eq : m = 2 * n := by omega
    subst hm_eq
    let Φ (σ : ι → Bool) : ℝ :=
      if ∃ u : ι, u.1 ∈ U ∧ u.1 = (n, n) ∧ σ u = true then 1 else 0
    have hΦ_mono : Monotone Φ := fun σ₁ σ₂ h₁₂ ↦ by
      dsimp only [Φ]
      split_ifs with hex₁ hex₂
      · exact le_rfl
      · obtain ⟨u, huU, huz, h₁⟩ := hex₁
        exact (hex₂ ⟨u, huU, huz, Bool.le_iff_imp.mp (h₁₂ u) h₁⟩).elim
      · norm_num
      · exact le_rfl
    have hΦ_inv (σ : ι → Bool) : Φ (fun i ↦ if i.1 ∈ U then σ i else true) = Φ σ := by
      dsimp only [Φ]
      have heqv : (∃ u : ι, u.1 ∈ U ∧ u.1 = (n, n) ∧ (if u.1 ∈ U then σ u else true) = true) ↔
          ∃ u : ι, u.1 ∈ U ∧ u.1 = (n, n) ∧ σ u = true :=
        exists_congr fun u ↦ and_congr_right fun huU ↦ by simp [huU]
      split_ifs with h₁ h₂ h₃
      · rfl
      · exact (h₂ (heqv.mp h₁)).elim
      · exact (h₁ (heqv.mpr h₃)).elim
      · rfl
    have hpt (η : Finset W) :
        Φ (targetGateFullConfig u₀ v₀ η) ≤ brickworkDiagObs p n (2 * n + 1) η := by
      simp only [Φ, brickworkDiagObs, lt_irrefl, ↓reduceIte, zeroMemObs]
      split_ifs with hex h0
      · exact le_rfl
      · exfalso
        obtain ⟨u, _, huz, hgate⟩ := hex
        have ⟨huη, _⟩ : (u₀ u).1 ∈ η ∧ (v₀ u).1 ∈ η := by
          simpa [targetGateFullConfig] using hgate
        have hzero : (u₀ u).1 = ⟨0, zero_mem_brickworkWindow M⟩ := by
          apply Subtype.ext
          change (u.1.1 : ℤ) - u.1.2 = 0
          rw [huz]; simp
        exact h0 (hzero ▸ huη)
      · norm_num
      · exact le_rfl
    rw [hf_m, orientedTargetReachProb_base p (n, n) (N := 2 * n) (by omega) hU_sub]
    exact (le_integral_bernoulliProdMeasure_of_active' p q (fun i : ι ↦ i.1 ∈ U) hq_active
      hΦ_mono hΦ_inv).trans ((contactSemigroup_targetGate_bernoulli H rate T hT.le B hdisj hedge
        u₀ v₀ Φ ξ).symm.trans_le (contactSemigroup_mono_fun H rate hT.le hpt ξ))

/-- Finite-horizon diagonal brickwork domination: reaching $(n, n)$ in oriented site percolation
is bounded above by the probability that $0$ is infected at time $(2 n + 1) T$ on `intLineGraph`. -/
theorem orientedDiagEvent_le_infected_zero_intLineGraph
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    (orientedQuadMeasure ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩).real
      (orientedDiagEvent n) ≤
      (contactGraphicalMeasure ℤ).real
        {ω | (0 : ℤ) ∈ (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
          (((2 * n + 1 : ℕ) : ℝ) * T)} := by
  let M := 2 * n + 1
  let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
  let : Fintype ↥(brickworkWindow M : Set ℤ) := (brickworkWindow M).fintypeCoeSort
  let GW := intLineGraph.induce (brickworkWindow M : Set ℤ)
  have hiter : ∀ (k : ℕ) (hk : k ≤ M) (ξ : Finset ↥(brickworkWindow M : Set ℤ)),
      brickworkDiagObs p n (M - k) ξ ≤
        contactSemigroup GW rate ((k : ℝ) * T) (brickworkDiagObs p n M) ξ := by
    intro k
    induction k with
    | zero => intro _ ξ; simp
    | succ k ih =>
      intro hk ξ
      have hstep := brickworkDiagObs_step_le hrate hT hp (n := n) (m := M - (k + 1)) (by omega) ξ
      have hsub : M - (k + 1) + 1 = M - k := by omega
      rw [hsub] at hstep
      have hcomp : ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T := by push_cast; ring
      rw [hcomp, contactSemigroup_add]
      exact hstep.trans (contactSemigroup_mono_fun GW rate hT.le (ih (by omega)) ξ)
  let z0 : ↥(brickworkWindow M : Set ℤ) := ⟨0, zero_mem_brickworkWindow M⟩
  let ξ₀ : Finset ↥(brickworkWindow M : Set ℤ) := {z0}
  have hU0 : activeGatesOnWindow' M 0 ξ₀ = {(0, 0)} := by
    ext z
    simp only [activeGatesOnWindow', orientedLevelFinset_zero, Finset.mem_filter,
      Finset.mem_singleton]
    refine ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, z0, Finset.mem_singleton_self z0, ?_⟩⟩
    subst hz; simp [z0, brickworkGate_zero]
  have hf0 : brickworkDiagObs p n 0 ξ₀ = (orientedQuadMeasure p).real (orientedDiagEvent n) := by
    simp only [brickworkDiagObs, M, Nat.zero_lt_succ, ↓reduceIte, hU0, orientedTargetReachProb,
      orientedTargetReachEvent, Finset.mem_singleton, exists_eq_left, orientedDiagEvent]
  have hfM : brickworkDiagObs p n M = zeroMemObs M := by
    ext η; simp [brickworkDiagObs, M]
  have hsemi : (orientedQuadMeasure p).real (orientedDiagEvent n) ≤
      contactSemigroup GW rate ((M : ℝ) * T) (zeroMemObs M) ξ₀ := by
    have hgoal := hiter M le_rfl ξ₀
    rwa [Nat.sub_self, hf0, hfM] at hgoal
  have htMT : 0 ≤ (M : ℝ) * T := mul_nonneg (Nat.cast_nonneg M) hT.le
  have hbridge : contactSemigroup GW rate ((M : ℝ) * T) (zeroMemObs M) ξ₀ =
      (contactGraphicalMeasure ↥(brickworkWindow M : Set ℤ)).real
        {ω' | z0 ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate
          (ξ₀ : Set _) ((M : ℝ) * T)} := by
    rw [← integral_canonicalHarrisEnv_eq_contactSemigroup GW rate (zeroMemObs M) ξ₀ htMT]
    let S := {ω' | z0 ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate
      (ξ₀ : Set _) ((M : ℝ) * T)}
    have hS_meas : MeasurableSet S :=
      measurableSet_mem_infectedSet GW rate (ξ₀ : Set _) z0 (ft := fun _ ↦ (M : ℝ) * T)
        measurable_const
    rw [show (∫ ω', zeroMemObs M (Finset.univ.filter fun v ↦
        @decide (v ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate (ξ₀ : Set _) ((M : ℝ) * T))
          (Classical.propDecidable _)) ∂(contactGraphicalMeasure _)) =
        ∫ ω', Set.indicator S (fun _ ↦ (1 : ℝ)) ω' ∂(contactGraphicalMeasure _) from
        congrArg (integral _) <| funext fun ω' ↦ by
          by_cases h : ω' ∈ S
          · rw [Set.indicator_of_mem h]
            have hmem : z0 ∈ Finset.univ.filter (fun v ↦
                @decide (v ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate
                  (ξ₀ : Set _) ((M : ℝ) * T)) (Classical.propDecidable _)) := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, @decide_eq_true _ (Classical.propDecidable _) h⟩
            exact ite_eq_left hmem
          · rw [Set.indicator_of_notMem h]
            have hnmem : z0 ∉ Finset.univ.filter (fun v ↦
                @decide (v ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate
                  (ξ₀ : Set _) ((M : ℝ) * T)) (Classical.propDecidable _)) := by
              rw [Finset.mem_filter]
              exact fun ⟨_, hd⟩ ↦ h (@of_decide_eq_true _ (Classical.propDecidable _) hd)
            exact ite_eq_right hnmem,
      integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
  let E_fin : Set (ContactGraphicalSample ℤ) :=
    comapGraphicalSample (Subtype.val : ↥(brickworkWindow M : Set ℤ) → ℤ) ⁻¹'
      {ω' | z0 ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate (ξ₀ : Set _) ((M : ℝ) * T)}
  have hE_fin_prob : (contactGraphicalMeasure ℤ).real E_fin =
      contactSemigroup GW rate ((M : ℝ) * T) (zeroMemObs M) ξ₀ := by
    have hS_meas : MeasurableSet
        {ω' | z0 ∈ (canonicalHarrisEnv rate ω').infectedSet GW rate (ξ₀ : Set _) ((M : ℝ) * T)} :=
      measurableSet_mem_infectedSet GW rate (ξ₀ : Set _) z0 (ft := fun _ ↦ (M : ℝ) * T)
        measurable_const
    rw [hbridge, measureReal_def, measureReal_def,
      (measurePreserving_comapGraphicalSample
        (Subtype.val_injective (p := (· ∈ (brickworkWindow M : Set ℤ))))).measure_preimage
        hS_meas.nullMeasurableSet]
  have hE_fin_sub : E_fin ⊆
      {ω | (0 : ℤ) ∈ (canonicalHarrisEnv rate ω).infectedSet
        intLineGraph rate {0} ((M : ℝ) * T)} := by
    rintro ω ⟨u, hu, hp⟩
    rw [canonicalHarrisEnv_comapGraphicalSample] at hp
    have hu0 : u = z0 := by simpa [ξ₀] using hu
    subst hu0
    exact ⟨0, Set.mem_singleton 0, hp.map_hom (SimpleGraph.Hom.comap Subtype.val intLineGraph)⟩
  exact hsemi.trans (hE_fin_prob.symm.trans_le (measureReal_mono hE_fin_sub))

end BrickworkTargetDomination

/-! ### Strong critical rate finiteness on $\mathbb{Z}$ and $\mathbb{T}^d$ ($d \ge 2$) -/

section StrongCritRateFiniteness

/-- For every $\lambda \ge 45056$, the one-dimensional contact process on `SimpleGraph.intLineGraph`
survives locally at $0$ with strictly positive probability. -/
theorem contactLocalTheta_intLineGraph_pos_of_le {rate : ℝ} (hrate : 45056 ≤ rate) :
    0 < contactLocalTheta intLineGraph rate {0} 0 := by
  obtain ⟨hlo, hhi⟩ := brickwork_gate_prob_ge_of_le hrate
  let T : ℝ := 1 / 4096
  have hT : 0 < T := by positivity
  have hrate1 : 1 ≤ rate := by linarith
  have hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp only [T]; linarith, hhi⟩
  let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
  have hθ_pos : 0 < orientedTheta p := orientedTheta_pos_of_le hlo
  let c : ℝ := (orientedTheta p / 2) ^ 2
  have hc_pos : 0 < c := by positivity
  let E : ℕ → Set (ContactGraphicalSample ℤ) := fun n ↦
    {ω | (0 : ℤ) ∈ (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
      (((2 * n + 1 : ℕ) : ℝ) * T)}
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_mem_infectedSet intLineGraph rate {0} 0
      (ft := fun _ ↦ ((2 * n + 1 : ℕ) : ℝ) * T) measurable_const
  have hE_ge (n : ℕ) : ENNReal.ofReal c ≤ contactGraphicalMeasure ℤ (E n) := by
    have h1 : c ≤ (contactGraphicalMeasure ℤ).real (E n) :=
      (orientedDiagEvent_le_infected_zero_intLineGraph hrate1 hT hp n).trans'
        (orientedQuadMeasure_diag_ge p n)
    rw [measureReal_def] at h1
    exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal_le)
  let U : ℕ → Set (ContactGraphicalSample ℤ) := fun N ↦ ⋃ n ≥ N, E n
  have hU_meas (N : ℕ) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE_meas n
  have hU_anti : Antitone U := fun N₁ N₂ hN ω hω ↦ by
    simp only [U, Set.mem_iUnion] at hω ⊢
    obtain ⟨n, hn, hEn⟩ := hω
    exact ⟨n, hN.trans hn, hEn⟩
  have hU_ge (N : ℕ) : ENNReal.ofReal c ≤ contactGraphicalMeasure ℤ (U N) :=
    (hE_ge N).trans (measure_mono (Set.subset_iUnion₂_of_subset N le_rfl Set.Subset.rfl))
  have hInter_ge : ENNReal.ofReal c ≤ contactGraphicalMeasure ℤ (⋂ N, U N) :=
    ge_of_tendsto (MeasureTheory.tendsto_measure_iInter_atTop
      (fun N ↦ (hU_meas N).nullMeasurableSet) hU_anti ⟨0, measure_ne_top _ _⟩)
      (Eventually.of_forall hU_ge)
  have hInter_sub : (⋂ N, U N) ⊆ localSurvivalEvent intLineGraph rate {0} 0 := by
    intro ω hω t
    obtain ⟨N, hN⟩ := exists_nat_gt (t / T)
    have hωN : ω ∈ U N := Set.mem_iInter.mp hω N
    simp only [U, Set.mem_iUnion] at hωN
    obtain ⟨n, hn, hEn⟩ := hωN
    refine ⟨((2 * n + 1 : ℕ) : ℝ) * T, ?_, hEn⟩
    have h1 : (N : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2 * n + 1 by omega)
    exact (div_lt_iff₀ hT).mp (hN.trans_le h1)
  have hloc_ge : ENNReal.ofReal c ≤
      contactGraphicalMeasure ℤ (localSurvivalEvent intLineGraph rate {0} 0) :=
    hInter_ge.trans (measure_mono hInter_sub)
  have hloc_real : c ≤ contactLocalTheta intLineGraph rate {0} 0 := by
    rw [contactLocalTheta_def, measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hloc_ge
  exact hc_pos.trans_le hloc_real

/-- Explicit upper bound $\lambda_c^{(2)}(\mathbb{Z}, 0) \le 45056$. -/
theorem contactStrongCritRate_intLineGraph_le :
    contactStrongCritRate intLineGraph 0 ≤ ENNReal.ofReal 45056 := by
  rw [contactStrongCritRate_def]
  exact sInf_le ⟨45056, ⟨by norm_num, contactLocalTheta_intLineGraph_pos_of_le le_rfl⟩, rfl⟩

/-- Monotonicity of `contactLocalTheta` along any injective graph homomorphism `f : H →g G`. -/
theorem _root_.SimpleGraph.Hom.contactLocalTheta_le_of_injective
    {V W : Type*} [Countable W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) (hf : Function.Injective f) (rate : ℝ) (A : Set W) (x : W) :
    contactLocalTheta H rate A x ≤ contactLocalTheta G rate (f '' A) (f x) := by
  have hpre : comapGraphicalSample f ⁻¹' localSurvivalEvent H rate A x ⊆
      localSurvivalEvent G rate (f '' A) (f x) := by
    intro ω hω t
    obtain ⟨s, hts, u, huA, hp⟩ := hω t
    rw [canonicalHarrisEnv_comapGraphicalSample] at hp
    exact ⟨s, hts, f u, Set.mem_image_of_mem f huA, hp.map_hom f⟩
  rw [contactLocalTheta_def, contactLocalTheta_def, measureReal_def, measureReal_def,
    ← (measurePreserving_comapGraphicalSample hf).measure_preimage
      (measurableSet_localSurvivalEvent H rate A x).nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpre)

/-- Monotonicity of `contactStrongCritRate` along any injective graph homomorphism `f : H →g G`:
$\lambda_c^{(2)}(G, f(x)) \le \lambda_c^{(2)}(H, x)$. -/
theorem _root_.SimpleGraph.Hom.le_contactStrongCritRate_of_injective
    {V W : Type*} [Countable W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) (hf : Function.Injective f) (x : W) :
    contactStrongCritRate G (f x) ≤ contactStrongCritRate H x := by
  rw [contactStrongCritRate_def, contactStrongCritRate_def]
  refine le_sInf ?_
  rintro _ ⟨rate, ⟨hr0, hpos⟩, rfl⟩
  have hle : contactLocalTheta H rate {x} x ≤ contactLocalTheta G rate {f x} (f x) := by
    simpa [Set.image_singleton] using f.contactLocalTheta_le_of_injective hf rate {x} x
  exact sInf_le ⟨rate, ⟨hr0, hpos.trans_le hle⟩, rfl⟩

/-- Explicit upper bound $\lambda_c^{(2)}(\mathbb{T}^d, o) \le 45056$ for all $d \ge 2$. -/
theorem contactStrongCritRate_regularTreeGraph_le {d : ℕ} (hd : 2 ≤ d) :
    contactStrongCritRate (regularTreeGraph d) (regularTreeRoot d) ≤ ENNReal.ofReal 45056 := by
  rw [← intLineToRegularTreeEmbedding_zero hd]
  exact ((intLineToRegularTreeEmbedding hd).toHom.le_contactStrongCritRate_of_injective
    (intLineToRegularTreeEmbedding hd).injective 0).trans contactStrongCritRate_intLineGraph_le

/-- Under standard Lean axioms, finiteness $\lambda_c^{(2)}(\mathbb{T}^d, o) < \infty$ for all $d
\ge 2$. -/
theorem contactStrongCritRate_regularTreeGraph_lt_top_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    contactStrongCritRate (regularTreeGraph d) (regularTreeRoot d) < ⊤ :=
  (contactStrongCritRate_regularTreeGraph_le hd).trans_lt ENNReal.ofReal_lt_top

end StrongCritRateFiniteness

end ProbabilityTheory
