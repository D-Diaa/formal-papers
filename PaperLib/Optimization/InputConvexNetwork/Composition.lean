module

public import PaperLib.Optimization.InputConvexNetwork.Epigraph
public import PaperLib.Optimization.InputConvexNetwork.Partial
public import PaperLib.Optimization.InputConvexNetwork.Recurrent

/-!
# PICNN Epigraph Tightness and Composed Encoder–Decoder Input Convex Networks

Reusable optimization infrastructure extending the FICNN, ICRNN, and PICNN modules to:

1. **PICNN Type I & Type II LP and Softplus epigraph reformulations** and ICRNN scalar epigraph
   dominance (`PicnnGated.IsEpigraphFeasible`, `PicnnGated.IsActEpigraphFeasible`,
   `PicnnAdditive.IsEpigraphFeasible`, `PicnnAdditive.IsActEpigraphFeasible`,
   `Icrnn.isEpigraphDominated_evalScalar`), where the output-activation predicates forward
   transparently to the canonical `Optimization.Ficnn.IsActEpigraphFeasible` from
   `PaperLib.Optimization.InputConvexNetwork.Epigraph` via `toFicnn`, enabling direct plug-in
   to multi-surrogate tightness.
2. **Coordinatewise (vector-valued) epigraph dominance, affine pre-composition, and concatenation**
   (`IsVecEpigraphDominated`, `IsVecEpigraphDominated.comp`, `convex_precomp_epigraphSet`,
   `IsConcatEpigraph`, `isVecEpigraphDominated_concat`, `convex_concatEpigraphSet`), covering
   heterogeneous multi-branch encoders such as concatenated ICRNN + FICNN architectures.
3. **Composed encoder–decoder epigraph convexity and exactness** (`IsComposedEpigraph`,
   `convex_composedEpigraphSet`, `isEpigraphDominated_composed`, `composed_epigraph_tight_at_opt`,
   and skip-free PICNN Type I / Type II + `Real.softplus` specializations).
4. **Sharpness counterexample and nontrivial `Fin 2` witnesses**: an explicit `Fin 2` composition
   where a single negative skip connection in the decoder destroys both convexity of the composed
   map and lower-boundedness (tightness) of the coupled epigraph relaxation, together with positive
   and negative witnesses for all new predicates.

## Main declarations

- **PICNN & ICRNN epigraph bridges**: `Optimization.PicnnGated.IsEpigraphFeasible`,
  `Optimization.PicnnGated.IsActEpigraphFeasible`, `Optimization.PicnnGated.convex_epigraphSet`,
  `Optimization.PicnnGated.isEpigraphDominated_evalScalar`,
  `Optimization.PicnnGated.epigraph_lp_tightness`,
  `Optimization.PicnnGated.softplus_epigraph_convex`,
  `Optimization.PicnnGated.isEpigraphDominated_softplus`,
  `Optimization.PicnnGated.softplus_epigraph_tight_at_opt`,
  `Optimization.PicnnAdditive.IsEpigraphFeasible`,
  `Optimization.PicnnAdditive.IsActEpigraphFeasible`,
  `Optimization.PicnnAdditive.convex_epigraphSet`,
  `Optimization.PicnnAdditive.isEpigraphDominated_evalScalar`,
  `Optimization.PicnnAdditive.epigraph_lp_tightness`,
  `Optimization.PicnnAdditive.softplus_epigraph_convex`,
  `Optimization.PicnnAdditive.isEpigraphDominated_softplus`,
  `Optimization.PicnnAdditive.softplus_epigraph_tight_at_opt`,
  `Optimization.Icrnn.isEpigraphDominated_evalScalar`.
- **Vector-valued epigraph dominance and concatenation**:
  `Optimization.IsVecEpigraphDominated`, `Optimization.IsVecEpigraphDominated.fwd_mem`,
  `Optimization.IsVecEpigraphDominated.le_of_epigraph`,
  `Optimization.Ficnn.isVecEpigraphDominated_eval`,
  `Optimization.Icrnn.isVecEpigraphDominated_eval`, `Optimization.IsVecEpigraphDominated.comp`,
  `Optimization.convex_precomp_epigraphSet`, `Optimization.IsConcatEpigraph`,
  `Optimization.isVecEpigraphDominated_concat`, `Optimization.convex_concatEpigraphSet`.
- **Composed encoder–decoder theorems**: `Optimization.IsComposedEpigraph`,
  `Optimization.convex_composedEpigraphSet`, `Optimization.isEpigraphDominated_composed`,
  `Optimization.composed_epigraph_tight_at_opt`,
  `Optimization.convex_composed_picnnGated_softplus_set`,
  `Optimization.isEpigraphDominated_composed_picnnGated_softplus`,
  `Optimization.convex_composed_picnnAdditive_softplus_set`,
  `Optimization.isEpigraphDominated_composed_picnnAdditive_softplus`.
- **Sharpness counterexample and `Fin 2` witnesses**:
  `Optimization.exists_neg_skip_decoder_breaks_convexity_and_tightness_fin2`,
  `Optimization.exists_isVecEpigraphDominated_fin2`,
  `Optimization.exists_not_isVecEpigraphDominated_fin2`,
  `Optimization.exists_isConcatEpigraph_and_not_fin2`,
  `Optimization.exists_isComposedEpigraph_and_not_fin2`,
  `Optimization.exists_picnn_epigraph_witnesses_fin2`.
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. PICNN Type I & Type II Epigraph Reformulations and ICRNN Scalar Dominance -/

private lemma fin1_eq_const {v : Fin 1 → ℝ} {t : ℝ} : (fun _ : Fin 1 ↦ t) = v ↔ t = v 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩

namespace PicnnGated

section EpigraphAPI

variable {k nIn nOut : ℕ} {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}

/-- LP epigraph feasibility of `(x, h, z)` for a `PicnnGated` at fixed auxiliary input `y` and
auxiliary/gate activations `σ₁`, `σ₃`, defined via its reduced `Ficnn`. -/
def IsEpigraphFeasible (net : PicnnGated nIn nOut hWidth vWidth) (σ₁ σ₃ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth)
    (z : Fin nOut → ℝ) : Prop :=
  (net.toFicnn σ₁ σ₃ y).IsEpigraphFeasible x h z

theorem isEpigraphFeasible_def (net : PicnnGated nIn nOut hWidth vWidth) (σ₁ σ₃ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth)
    (z : Fin nOut → ℝ) :
    net.IsEpigraphFeasible σ₁ σ₃ y x h z = (net.toFicnn σ₁ σ₃ y).IsEpigraphFeasible x h z := rfl

@[simp, grind =]
theorem isEpigraphFeasible_iff (net : PicnnGated nIn nOut hWidth vWidth) (σ₁ σ₃ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth)
    (z : Fin nOut → ℝ) :
    net.IsEpigraphFeasible σ₁ σ₃ y x h z ↔ (net.toFicnn σ₁ σ₃ y).IsEpigraphFeasible x h z := Iff.rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Output-activation epigraph feasibility of `(x, h, t)` for a single-output `PicnnGated` at fixed
auxiliary input `y` and scalar output activation `ψ`, forwarding transparently to the canonical
`Optimization.Ficnn.IsActEpigraphFeasible` on the reduced `Ficnn` `net.toFicnn σ₁ σ₃ y`. -/
abbrev IsActEpigraphFeasible (net : PicnnGated nIn 1 hWidth vWidth) (σ₁ σ₃ ψ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth) (t : ℝ) : Prop :=
  (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible ψ x h t

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Definitional equality linking `PicnnGated.IsActEpigraphFeasible` to the canonical
`Optimization.Ficnn.IsActEpigraphFeasible` on `net.toFicnn σ₁ σ₃ y`. -/
theorem isActEpigraphFeasible_def (net : PicnnGated nIn 1 hWidth vWidth) (σ₁ σ₃ ψ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth) (t : ℝ) :
    net.IsActEpigraphFeasible σ₁ σ₃ ψ y x h t =
      (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible ψ x h t := rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Equivalence linking `PicnnGated.IsActEpigraphFeasible` to the canonical
`Optimization.Ficnn.IsActEpigraphFeasible` on `net.toFicnn σ₁ σ₃ y`. -/
theorem isActEpigraphFeasible_iff (net : PicnnGated nIn 1 hWidth vWidth) (σ₁ σ₃ ψ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth) (t : ℝ) :
    net.IsActEpigraphFeasible σ₁ σ₃ ψ y x h t ↔
      (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible ψ x h t := Iff.rfl

/-- Convexity of the LP epigraph feasible set of a `PicnnGated` over any convex set `S` at fixed
auxiliary input `y`. -/
theorem convex_epigraphSet (net : PicnnGated nIn nOut hWidth vWidth) (σ₁ σ₃ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) {S : Set (Fin nIn → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × (Fin nOut → ℝ) |
      p.1 ∈ S ∧ net.IsEpigraphFeasible σ₁ σ₃ y p.1 p.2.1 p.2.2} :=
  (net.toFicnn σ₁ σ₃ y).convex_epigraphSet hS

private lemma evalHidden_fun_eq_toFicnn (net : PicnnGated nIn nOut hWidth vWidth)
    (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalHidden σ₁ σ₂ σ₃ x y = (net.toFicnn σ₁ σ₃ y).evalHidden σ₂ x :=
  funext fun l ↦ net.evalHidden_eq_toFicnn σ₁ σ₂ σ₃ x y l

/-- A single-output ReLU `PicnnGated` with nonnegative convex weights and `σ₃ ≥ 0` is
epigraph-dominated at any fixed auxiliary input `y`. -/
theorem isEpigraphDominated_evalScalar (net : PicnnGated nIn 1 hWidth vWidth)
    {σ₁ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    IsEpigraphDominated (fun x ↦ net.evalScalar σ₁ Real.relu σ₃ x y)
      (fun x h t ↦ net.IsEpigraphFeasible σ₁ σ₃ y x h (fun _ ↦ t))
      (fun x ↦ net.evalHidden σ₁ Real.relu σ₃ x y) := by
  have hdom := (net.toFicnn σ₁ σ₃ y).isEpigraphDominated_evalScalar (isNonnegWeights_toFicnn hW hσ₃)
  refine ⟨fun x ↦ ?_, fun x h t hfeas ↦ ?_⟩
  · dsimp only
    rw [isEpigraphFeasible_iff, evalHidden_fun_eq_toFicnn, evalScalar_eq_toFicnn,
      Ficnn.isEpigraphFeasible_iff, fin1_eq_const]
    exact hdom.fwd_mem x
  · dsimp only at hfeas ⊢
    rw [isEpigraphFeasible_iff, Ficnn.isEpigraphFeasible_iff, fin1_eq_const] at hfeas
    rw [evalScalar_eq_toFicnn]
    exact hdom.le_of_epigraph hfeas

/-- LP epigraph tightness at optimality for a single-output ReLU `PicnnGated` at fixed auxiliary
input `y` under `net.IsNonnegWeights`, `σ₃ ≥ 0`, and `0 < lam`. -/
theorem epigraph_lp_tightness (net : PicnnGated nIn 1 hWidth vWidth)
    {σ₁ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : Ficnn.HiddenState hWidth} {zOpt : ℝ}
    (hx : xOpt ∈ S) (hfeas : net.IsEpigraphFeasible σ₁ σ₃ y xOpt hOpt (fun _ ↦ zOpt))
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphFeasible σ₁ σ₃ y p.1 p.2.1 (fun _ ↦ p.2.2)}
      (xOpt, hOpt, zOpt)) :
    zOpt = net.evalScalar σ₁ Real.relu σ₃ xOpt y ∧
    (net.toFicnn σ₁ σ₃ y).IsExactReluHidden xOpt (net.evalHidden σ₁ Real.relu σ₃ xOpt y) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphFeasible σ₁ σ₃ y p.1 p.2.1 (fun _ ↦ p.2.2)}
      (xOpt, net.evalHidden σ₁ Real.relu σ₃ xOpt y, net.evalScalar σ₁ Real.relu σ₃ xOpt y) ∧
    IsMinOn (fun x ↦ g x + lam * net.evalScalar σ₁ Real.relu σ₃ x y) S xOpt := by
  obtain ⟨hz, hmin_fwd, hmin_x⟩ :=
    singleSurrogate_epigraph_tight_at_opt hlam
      (net.isEpigraphDominated_evalScalar y hW hσ₃) hx hfeas hmin
  exact ⟨hz,
    by rw [evalHidden_fun_eq_toFicnn]
       exact (net.toFicnn σ₁ σ₃ y).isExactReluHidden_evalHidden xOpt,
    hmin_fwd, hmin_x⟩

/-- Convexity of the `Real.softplus` output epigraph feasible set of a single-output `PicnnGated`
over any convex decision set `S` at fixed auxiliary input `y`. -/
theorem softplus_epigraph_convex (net : PicnnGated nIn 1 hWidth vWidth)
    (σ₁ σ₃ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) {S : Set (Fin nIn → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ |
      p.1 ∈ S ∧ (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2} :=
  (net.toFicnn σ₁ σ₃ y).softplus_epigraph_convex hS

/-- A single-output ReLU `PicnnGated` with nonnegative convex weights, `σ₃ ≥ 0`, and `Real.softplus`
output activation is epigraph-dominated at any fixed auxiliary input `y`. -/
theorem isEpigraphDominated_softplus (net : PicnnGated nIn 1 hWidth vWidth)
    {σ₁ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    IsEpigraphDominated (fun x ↦ Real.softplus (net.evalScalar σ₁ Real.relu σ₃ x y))
      ((net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible Real.softplus)
      (fun x ↦ net.evalHidden σ₁ Real.relu σ₃ x y) := by
  have hdom := (net.toFicnn σ₁ σ₃ y).isEpigraphDominated_softplus (isNonnegWeights_toFicnn hW hσ₃)
  refine ⟨fun x ↦ ?_, fun x h t hfeas ↦ ?_⟩
  · dsimp only
    rw [evalHidden_fun_eq_toFicnn, evalScalar_eq_toFicnn]
    exact hdom.fwd_mem x
  · dsimp only
    rw [evalScalar_eq_toFicnn]
    exact hdom.le_of_epigraph hfeas

/-- Optimality tightness for the `Real.softplus` output epigraph relaxation of a single-output ReLU
`PicnnGated` at fixed auxiliary input `y` under `net.IsNonnegWeights`, `σ₃ ≥ 0`, and `0 < lam`. -/
theorem softplus_epigraph_tight_at_opt (net : PicnnGated nIn 1 hWidth vWidth)
    {σ₁ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : Ficnn.HiddenState hWidth} {zOpt : ℝ}
    (hx : xOpt ∈ S)
    (hfeas : (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible Real.softplus xOpt hOpt zOpt)
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2}
      (xOpt, hOpt, zOpt)) :
    zOpt = Real.softplus (net.evalScalar σ₁ Real.relu σ₃ xOpt y) ∧
    zOpt = Real.softplus ((net.toFicnn σ₁ σ₃ y).epigraphOutput xOpt hOpt 0) ∧
    (net.toFicnn σ₁ σ₃ y).epigraphOutput xOpt hOpt 0 = net.evalScalar σ₁ Real.relu σ₃ xOpt y ∧
    (net.toFicnn σ₁ σ₃ y).IsExactReluHidden xOpt (net.evalHidden σ₁ Real.relu σ₃ xOpt y) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ (net.toFicnn σ₁ σ₃ y).IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2}
      (xOpt, net.evalHidden σ₁ Real.relu σ₃ xOpt y,
        Real.softplus (net.evalScalar σ₁ Real.relu σ₃ xOpt y)) ∧
    IsMinOn (fun x ↦ g x + lam * Real.softplus (net.evalScalar σ₁ Real.relu σ₃ x y)) S xOpt := by
  have htight := (net.toFicnn σ₁ σ₃ y).softplus_epigraph_tight_at_opt
    (isNonnegWeights_toFicnn hW hσ₃) hlam hx hfeas hmin
  have hfn : (fun x ↦ g x + lam * Real.softplus (net.evalScalar σ₁ Real.relu σ₃ x y)) =
      (fun x ↦ g x + lam * Real.softplus ((net.toFicnn σ₁ σ₃ y).evalScalar Real.relu x)) :=
    funext fun x ↦ by rw [evalScalar_eq_toFicnn]
  rw [evalScalar_eq_toFicnn, evalHidden_fun_eq_toFicnn, hfn]
  exact htight

end EpigraphAPI

end PicnnGated

namespace PicnnAdditive

section EpigraphAPI

variable {k nIn nOut : ℕ} {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}

/-- LP epigraph feasibility of `(x, h, z)` for a `PicnnAdditive` at fixed auxiliary input `y` and
auxiliary activation `σ₁`, defined via its reduced `Ficnn`. -/
def IsEpigraphFeasible (net : PicnnAdditive nIn nOut hWidth vWidth) (σ₁ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth)
    (z : Fin nOut → ℝ) : Prop :=
  (net.toFicnn σ₁ y).IsEpigraphFeasible x h z

theorem isEpigraphFeasible_def (net : PicnnAdditive nIn nOut hWidth vWidth) (σ₁ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth)
    (z : Fin nOut → ℝ) :
    net.IsEpigraphFeasible σ₁ y x h z = (net.toFicnn σ₁ y).IsEpigraphFeasible x h z := rfl

@[simp, grind =]
theorem isEpigraphFeasible_iff (net : PicnnAdditive nIn nOut hWidth vWidth) (σ₁ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth)
    (z : Fin nOut → ℝ) :
    net.IsEpigraphFeasible σ₁ y x h z ↔ (net.toFicnn σ₁ y).IsEpigraphFeasible x h z := Iff.rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Output-activation epigraph feasibility of `(x, h, t)` for a single-output `PicnnAdditive` at
fixed auxiliary input `y` and scalar output activation `ψ`, forwarding transparently to the
canonical `Optimization.Ficnn.IsActEpigraphFeasible` on the reduced `Ficnn` `net.toFicnn σ₁ y`. -/
abbrev IsActEpigraphFeasible (net : PicnnAdditive nIn 1 hWidth vWidth) (σ₁ ψ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth) (t : ℝ) : Prop :=
  (net.toFicnn σ₁ y).IsActEpigraphFeasible ψ x h t

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Definitional equality linking `PicnnAdditive.IsActEpigraphFeasible` to the canonical
`Optimization.Ficnn.IsActEpigraphFeasible` on `net.toFicnn σ₁ y`. -/
theorem isActEpigraphFeasible_def (net : PicnnAdditive nIn 1 hWidth vWidth) (σ₁ ψ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth) (t : ℝ) :
    net.IsActEpigraphFeasible σ₁ ψ y x h t = (net.toFicnn σ₁ y).IsActEpigraphFeasible ψ x h t := rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Equivalence linking `PicnnAdditive.IsActEpigraphFeasible` to the canonical
`Optimization.Ficnn.IsActEpigraphFeasible` on `net.toFicnn σ₁ y`. -/
theorem isActEpigraphFeasible_iff (net : PicnnAdditive nIn 1 hWidth vWidth) (σ₁ ψ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) (x : Fin nIn → ℝ) (h : Ficnn.HiddenState hWidth) (t : ℝ) :
    net.IsActEpigraphFeasible σ₁ ψ y x h t ↔ (net.toFicnn σ₁ y).IsActEpigraphFeasible ψ x h t :=
  Iff.rfl

/-- Convexity of the LP epigraph feasible set of a `PicnnAdditive` over any convex set `S` at fixed
auxiliary input `y`. -/
theorem convex_epigraphSet (net : PicnnAdditive nIn nOut hWidth vWidth) (σ₁ : ℝ → ℝ)
    (y : Fin (vWidth 0) → ℝ) {S : Set (Fin nIn → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × (Fin nOut → ℝ) |
      p.1 ∈ S ∧ net.IsEpigraphFeasible σ₁ y p.1 p.2.1 p.2.2} :=
  (net.toFicnn σ₁ y).convex_epigraphSet hS

private lemma evalHidden_fun_eq_toFicnn (net : PicnnAdditive nIn nOut hWidth vWidth)
    (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalHidden σ₁ σ₂ x y = (net.toFicnn σ₁ y).evalHidden σ₂ x :=
  funext fun l ↦ net.evalHidden_eq_toFicnn σ₁ σ₂ x y l

/-- A single-output ReLU `PicnnAdditive` with nonnegative convex weights is epigraph-dominated at
any fixed auxiliary input `y`. -/
theorem isEpigraphDominated_evalScalar (net : PicnnAdditive nIn 1 hWidth vWidth)
    {σ₁ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ) (hW : net.IsNonnegWeights) :
    IsEpigraphDominated (fun x ↦ net.evalScalar σ₁ Real.relu x y)
      (fun x h t ↦ net.IsEpigraphFeasible σ₁ y x h (fun _ ↦ t))
      (fun x ↦ net.evalHidden σ₁ Real.relu x y) := by
  have hdom := (net.toFicnn σ₁ y).isEpigraphDominated_evalScalar (isNonnegWeights_toFicnn hW)
  refine ⟨fun x ↦ ?_, fun x h t hfeas ↦ ?_⟩
  · dsimp only
    rw [isEpigraphFeasible_iff, evalHidden_fun_eq_toFicnn, evalScalar_eq_toFicnn,
      Ficnn.isEpigraphFeasible_iff, fin1_eq_const]
    exact hdom.fwd_mem x
  · dsimp only at hfeas ⊢
    rw [isEpigraphFeasible_iff, Ficnn.isEpigraphFeasible_iff, fin1_eq_const] at hfeas
    rw [evalScalar_eq_toFicnn]
    exact hdom.le_of_epigraph hfeas

/-- LP epigraph tightness at optimality for a single-output ReLU `PicnnAdditive` at fixed auxiliary
input `y` under `net.IsNonnegWeights` and `0 < lam`. -/
theorem epigraph_lp_tightness (net : PicnnAdditive nIn 1 hWidth vWidth)
    {σ₁ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ) (hW : net.IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : Ficnn.HiddenState hWidth} {zOpt : ℝ}
    (hx : xOpt ∈ S) (hfeas : net.IsEpigraphFeasible σ₁ y xOpt hOpt (fun _ ↦ zOpt))
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphFeasible σ₁ y p.1 p.2.1 (fun _ ↦ p.2.2)}
      (xOpt, hOpt, zOpt)) :
    zOpt = net.evalScalar σ₁ Real.relu xOpt y ∧
    (net.toFicnn σ₁ y).IsExactReluHidden xOpt (net.evalHidden σ₁ Real.relu xOpt y) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphFeasible σ₁ y p.1 p.2.1 (fun _ ↦ p.2.2)}
      (xOpt, net.evalHidden σ₁ Real.relu xOpt y, net.evalScalar σ₁ Real.relu xOpt y) ∧
    IsMinOn (fun x ↦ g x + lam * net.evalScalar σ₁ Real.relu x y) S xOpt := by
  obtain ⟨hz, hmin_fwd, hmin_x⟩ :=
    singleSurrogate_epigraph_tight_at_opt hlam
      (net.isEpigraphDominated_evalScalar y hW) hx hfeas hmin
  exact ⟨hz,
    by rw [evalHidden_fun_eq_toFicnn]; exact (net.toFicnn σ₁ y).isExactReluHidden_evalHidden xOpt,
    hmin_fwd, hmin_x⟩

/-- Convexity of the `Real.softplus` output epigraph feasible set of a single-output
`PicnnAdditive` over any convex decision set `S` at fixed auxiliary input `y`. -/
theorem softplus_epigraph_convex (net : PicnnAdditive nIn 1 hWidth vWidth)
    (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) {S : Set (Fin nIn → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ |
      p.1 ∈ S ∧ (net.toFicnn σ₁ y).IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2} :=
  (net.toFicnn σ₁ y).softplus_epigraph_convex hS

/-- A single-output ReLU `PicnnAdditive` with nonnegative convex weights and `Real.softplus` output
activation is epigraph-dominated at any fixed auxiliary input `y`. -/
theorem isEpigraphDominated_softplus (net : PicnnAdditive nIn 1 hWidth vWidth)
    {σ₁ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ) (hW : net.IsNonnegWeights) :
    IsEpigraphDominated (fun x ↦ Real.softplus (net.evalScalar σ₁ Real.relu x y))
      ((net.toFicnn σ₁ y).IsActEpigraphFeasible Real.softplus)
      (fun x ↦ net.evalHidden σ₁ Real.relu x y) := by
  have hdom := (net.toFicnn σ₁ y).isEpigraphDominated_softplus (isNonnegWeights_toFicnn hW)
  refine ⟨fun x ↦ ?_, fun x h t hfeas ↦ ?_⟩
  · dsimp only
    rw [evalHidden_fun_eq_toFicnn, evalScalar_eq_toFicnn]
    exact hdom.fwd_mem x
  · dsimp only
    rw [evalScalar_eq_toFicnn]
    exact hdom.le_of_epigraph hfeas

/-- Optimality tightness for the `Real.softplus` output epigraph relaxation of a single-output ReLU
`PicnnAdditive` at fixed auxiliary input `y` under `net.IsNonnegWeights` and `0 < lam`. -/
theorem softplus_epigraph_tight_at_opt (net : PicnnAdditive nIn 1 hWidth vWidth)
    {σ₁ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ) (hW : net.IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : Ficnn.HiddenState hWidth} {zOpt : ℝ}
    (hx : xOpt ∈ S) (hfeas : (net.toFicnn σ₁ y).IsActEpigraphFeasible Real.softplus xOpt hOpt zOpt)
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ (net.toFicnn σ₁ y).IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2}
      (xOpt, hOpt, zOpt)) :
    zOpt = Real.softplus (net.evalScalar σ₁ Real.relu xOpt y) ∧
    zOpt = Real.softplus ((net.toFicnn σ₁ y).epigraphOutput xOpt hOpt 0) ∧
    (net.toFicnn σ₁ y).epigraphOutput xOpt hOpt 0 = net.evalScalar σ₁ Real.relu xOpt y ∧
    (net.toFicnn σ₁ y).IsExactReluHidden xOpt (net.evalHidden σ₁ Real.relu xOpt y) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × Ficnn.HiddenState hWidth × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ (net.toFicnn σ₁ y).IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2}
      (xOpt, net.evalHidden σ₁ Real.relu xOpt y,
        Real.softplus (net.evalScalar σ₁ Real.relu xOpt y)) ∧
    IsMinOn (fun x ↦ g x + lam * Real.softplus (net.evalScalar σ₁ Real.relu x y)) S xOpt := by
  have htight := (net.toFicnn σ₁ y).softplus_epigraph_tight_at_opt
    (isNonnegWeights_toFicnn hW) hlam hx hfeas hmin
  have hfn : (fun x ↦ g x + lam * Real.softplus (net.evalScalar σ₁ Real.relu x y)) =
      (fun x ↦ g x + lam * Real.softplus ((net.toFicnn σ₁ y).evalScalar Real.relu x)) :=
    funext fun x ↦ by rw [evalScalar_eq_toFicnn]
  rw [evalScalar_eq_toFicnn, evalHidden_fun_eq_toFicnn, hfn]
  exact htight

end EpigraphAPI

end PicnnAdditive

/-- A single-output ReLU `Icrnn` with nonnegative recurrent and output weights is scalar
epigraph-dominated by its unrolled LP epigraph reformulation, enabling direct plug-in to
`multiSurrogate_epigraph_tight_at_opt`. -/
theorem Icrnn.isEpigraphDominated_evalScalar {T nIn nHid : ℕ} (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights) :
    IsEpigraphDominated (net.evalScalar Real.relu)
      (fun x h t ↦ net.IsEpigraphFeasible x h (fun _ ↦ t))
      (net.evalState Real.relu) := by
  refine ⟨fun x ↦ ?_, fun _ _ _ hfeas ↦ net.evalScalar_le_of_isEpigraphFeasible hW hfeas⟩
  dsimp only
  have heq : (fun _ : Fin 1 ↦ net.evalScalar Real.relu x) = net.eval Real.relu x :=
    fin1_eq_const.mpr (net.evalScalar_def Real.relu x)
  rw [heq]
  exact net.isEpigraphFeasible_eval x

/-! ### 2. Vector-Valued Epigraph Dominance, Pre-Composition, and Concatenation -/

section VectorEpigraph

variable {X H : Type*} {m : ℕ}

/-- Coordinatewise (vector-valued) epigraph dominance of a map `f : X → Fin m → ℝ` by an epigraph
relation `E : X → H → (Fin m → ℝ) → Prop` with canonical forward witness `hFwd : X → H`:
`(hFwd x, f x)` is feasible for every `x`, and every feasible `(h, z)` coordinatewise upper-bounds
`f x`. -/
def IsVecEpigraphDominated (f : X → Fin m → ℝ) (E : X → H → (Fin m → ℝ) → Prop)
    (hFwd : X → H) : Prop :=
  (∀ x, E x (hFwd x) (f x)) ∧ (∀ x h z, E x h z → ∀ j, f x j ≤ z j)

theorem isVecEpigraphDominated_def (f : X → Fin m → ℝ) (E : X → H → (Fin m → ℝ) → Prop)
    (hFwd : X → H) :
    IsVecEpigraphDominated f E hFwd =
      ((∀ x, E x (hFwd x) (f x)) ∧ (∀ x h z, E x h z → ∀ j, f x j ≤ z j)) := rfl

@[simp, grind =]
theorem isVecEpigraphDominated_iff (f : X → Fin m → ℝ) (E : X → H → (Fin m → ℝ) → Prop)
    (hFwd : X → H) :
    IsVecEpigraphDominated f E hFwd ↔
      (∀ x, E x (hFwd x) (f x)) ∧ (∀ x h z, E x h z → ∀ j, f x j ≤ z j) := Iff.rfl

/-- Canonical forward-pass feasibility extracted from `IsVecEpigraphDominated`. -/
theorem IsVecEpigraphDominated.fwd_mem {f : X → Fin m → ℝ} {E : X → H → (Fin m → ℝ) → Prop}
    {hFwd : X → H} (hdom : IsVecEpigraphDominated f E hFwd) (x : X) : E x (hFwd x) (f x) :=
  hdom.1 x

/-- Coordinatewise lower-bound dominance extracted from `IsVecEpigraphDominated`. -/
theorem IsVecEpigraphDominated.le_of_epigraph {f : X → Fin m → ℝ} {E : X → H → (Fin m → ℝ) → Prop}
    {hFwd : X → H} (hdom : IsVecEpigraphDominated f E hFwd) {x : X} {h : H} {z : Fin m → ℝ}
    (hE : E x h z) (j : Fin m) : f x j ≤ z j :=
  hdom.2 x h z hE j

/-- Every multi-output ReLU `Ficnn` with nonnegative weights is coordinatewise epigraph-dominated
by its LP epigraph formulation. -/
theorem Ficnn.isVecEpigraphDominated_eval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (hW : net.IsNonnegWeights) :
    IsVecEpigraphDominated (net.eval Real.relu) net.IsEpigraphFeasible
      (net.evalHidden Real.relu) :=
  ⟨net.isEpigraphFeasible_eval, fun _ _ _ hfeas j ↦ net.eval_le_of_isEpigraphFeasible hW hfeas j⟩

/-- Every multi-output ReLU `Icrnn` with nonnegative recurrent and output weights is coordinatewise
epigraph-dominated by its unrolled LP epigraph formulation. -/
theorem Icrnn.isVecEpigraphDominated_eval {T nIn nHid nOut : ℕ}
    (net : Icrnn T nIn nHid nOut) (hW : net.IsNonnegWeights) :
    IsVecEpigraphDominated (net.eval Real.relu) net.IsEpigraphFeasible (net.evalState Real.relu) :=
  ⟨net.isEpigraphFeasible_eval, fun _ _ _ hfeas j ↦ net.eval_le_of_isEpigraphFeasible hW hfeas j⟩

/-- Pre-composition with an arbitrary input map `φ : X' → X` preserves coordinatewise epigraph
dominance. -/
theorem IsVecEpigraphDominated.comp {X' : Type*} {f : X → Fin m → ℝ}
    {E : X → H → (Fin m → ℝ) → Prop} {hFwd : X → H}
    (hdom : IsVecEpigraphDominated f E hFwd) (φ : X' → X) :
    IsVecEpigraphDominated (fun x ↦ f (φ x)) (fun x h z ↦ E (φ x) h z) (fun x ↦ hFwd (φ x)) :=
  ⟨fun x ↦ hdom.fwd_mem (φ x), fun _ _ _ hE j ↦ hdom.le_of_epigraph hE j⟩

/-- Pre-composing a convex epigraph relation with an affine map `φ : X' →ᵃ[ℝ] X` preserves
convexity of the feasible set over any convex domain `S`. -/
theorem convex_precomp_epigraphSet {X' : Type*}
    [AddCommGroup X'] [Module ℝ X'] [AddCommGroup X] [Module ℝ X] [AddCommMonoid H] [SMul ℝ H]
    {S : Set X'} {T : Set X} {E : X → H → (Fin m → ℝ) → Prop}
    (φ : X' →ᵃ[ℝ] X) (hS : Convex ℝ S) (hφ : ∀ x ∈ S, φ x ∈ T)
    (hE : Convex ℝ {p : X × H × (Fin m → ℝ) | p.1 ∈ T ∧ E p.1 p.2.1 p.2.2}) :
    Convex ℝ {p : X' × H × (Fin m → ℝ) | p.1 ∈ S ∧ E (φ p.1) p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hstep := hE (x := (φ p₁.1, p₁.2.1, p₁.2.2)) ⟨hφ p₁.1 hp₁.1, hp₁.2⟩
    (y := (φ p₂.1, p₂.2.1, p₂.2.2)) ⟨hφ p₂.1 hp₂.1, hp₂.2⟩ ha hb hab
  have hlin : φ (a • p₁.1 + b • p₂.1) = a • φ p₁.1 + b • φ p₂.1 := by
    have hcombo : a • p₁.1 + b • p₂.1 = AffineMap.lineMap p₁.1 p₂.1 b := by
      rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - b = a by linarith]
    rw [hcombo, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      show (1 : ℝ) - b = a by linarith]
  refine ⟨hS hp₁.1 hp₂.1 ha hb hab, ?_⟩
  change E (φ (a • p₁.1 + b • p₂.1)) (a • p₁.2.1 + b • p₂.2.1) (a • p₁.2.2 + b • p₂.2.2)
  rw [hlin]
  exact hstep.2

/-- Coupled epigraph predicate for concatenating two vector-valued epigraph-dominated encoders
`E₁` (output dimension `m₁`) and `E₂` (output dimension `m₂`) via `Fin.append`. The component
outputs `(z₁, z₂)` are carried explicitly in the internal state so all constraints stay
quantifier-free. -/
def IsConcatEpigraph {H₁ H₂ : Type*} {m₁ m₂ : ℕ}
    (E₁ : X → H₁ → (Fin m₁ → ℝ) → Prop) (E₂ : X → H₂ → (Fin m₂ → ℝ) → Prop)
    (x : X) (h : (H₁ × H₂) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ))) (z : Fin (m₁ + m₂) → ℝ) : Prop :=
  E₁ x h.1.1 h.2.1 ∧ E₂ x h.1.2 h.2.2 ∧ z = Fin.append h.2.1 h.2.2

theorem isConcatEpigraph_def {H₁ H₂ : Type*} {m₁ m₂ : ℕ}
    (E₁ : X → H₁ → (Fin m₁ → ℝ) → Prop) (E₂ : X → H₂ → (Fin m₂ → ℝ) → Prop)
    (x : X) (h : (H₁ × H₂) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ))) (z : Fin (m₁ + m₂) → ℝ) :
    IsConcatEpigraph E₁ E₂ x h z =
      (E₁ x h.1.1 h.2.1 ∧ E₂ x h.1.2 h.2.2 ∧ z = Fin.append h.2.1 h.2.2) := rfl

@[simp, grind =]
theorem isConcatEpigraph_iff {H₁ H₂ : Type*} {m₁ m₂ : ℕ}
    (E₁ : X → H₁ → (Fin m₁ → ℝ) → Prop) (E₂ : X → H₂ → (Fin m₂ → ℝ) → Prop)
    (x : X) (h : (H₁ × H₂) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ))) (z : Fin (m₁ + m₂) → ℝ) :
    IsConcatEpigraph E₁ E₂ x h z ↔
      E₁ x h.1.1 h.2.1 ∧ E₂ x h.1.2 h.2.2 ∧ z = Fin.append h.2.1 h.2.2 := Iff.rfl

private lemma fin_append_combo {m₁ m₂ : ℕ} (a b : ℝ)
    (u₁ v₁ : Fin m₁ → ℝ) (u₂ v₂ : Fin m₂ → ℝ) :
    Fin.append (a • u₁ + b • v₁) (a • u₂ + b • v₂) =
      a • Fin.append u₁ u₂ + b • Fin.append v₁ v₂ := by
  funext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Pair concatenation via `Fin.append` preserves coordinatewise epigraph dominance. -/
theorem isVecEpigraphDominated_concat {H₁ H₂ : Type*} {m₁ m₂ : ℕ}
    {f₁ : X → Fin m₁ → ℝ} {E₁ : X → H₁ → (Fin m₁ → ℝ) → Prop} {hFwd₁ : X → H₁}
    {f₂ : X → Fin m₂ → ℝ} {E₂ : X → H₂ → (Fin m₂ → ℝ) → Prop} {hFwd₂ : X → H₂}
    (hdom₁ : IsVecEpigraphDominated f₁ E₁ hFwd₁)
    (hdom₂ : IsVecEpigraphDominated f₂ E₂ hFwd₂) :
    IsVecEpigraphDominated (fun x ↦ Fin.append (f₁ x) (f₂ x))
      (IsConcatEpigraph E₁ E₂) (fun x ↦ ((hFwd₁ x, hFwd₂ x), (f₁ x, f₂ x))) := by
  refine ⟨fun x ↦ ⟨hdom₁.fwd_mem x, hdom₂.fwd_mem x, rfl⟩, fun x h z ⟨hE₁, hE₂, hz⟩ j ↦ ?_⟩
  rw [hz]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simpa only [Fin.append_left] using hdom₁.le_of_epigraph hE₁ i
  · simpa only [Fin.append_right] using hdom₂.le_of_epigraph hE₂ i

/-- Pair concatenation preserves convexity of the coupled epigraph feasible set. -/
theorem convex_concatEpigraphSet {H₁ H₂ : Type*} {m₁ m₂ : ℕ}
    [AddCommMonoid X] [SMul ℝ X] [AddCommMonoid H₁] [SMul ℝ H₁] [AddCommMonoid H₂] [SMul ℝ H₂]
    {S : Set X} {E₁ : X → H₁ → (Fin m₁ → ℝ) → Prop} {E₂ : X → H₂ → (Fin m₂ → ℝ) → Prop}
    (hE₁ : Convex ℝ {p : X × H₁ × (Fin m₁ → ℝ) | p.1 ∈ S ∧ E₁ p.1 p.2.1 p.2.2})
    (hE₂ : Convex ℝ {p : X × H₂ × (Fin m₂ → ℝ) | p.1 ∈ S ∧ E₂ p.1 p.2.1 p.2.2}) :
    Convex ℝ {p : X × ((H₁ × H₂) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ))) × (Fin (m₁ + m₂) → ℝ) |
      p.1 ∈ S ∧ IsConcatEpigraph E₁ E₂ p.1 p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have h1 := hE₁ (x := (p₁.1, p₁.2.1.1.1, p₁.2.1.2.1)) ⟨hp₁.1, hp₁.2.1⟩
    (y := (p₂.1, p₂.2.1.1.1, p₂.2.1.2.1)) ⟨hp₂.1, hp₂.2.1⟩ ha hb hab
  have h2 := hE₂ (x := (p₁.1, p₁.2.1.1.2, p₁.2.1.2.2)) ⟨hp₁.1, hp₁.2.2.1⟩
    (y := (p₂.1, p₂.2.1.1.2, p₂.2.1.2.2)) ⟨hp₂.1, hp₂.2.2.1⟩ ha hb hab
  refine ⟨h1.1, h1.2, h2.2, ?_⟩
  change a • p₁.2.2 + b • p₂.2.2 =
    Fin.append (a • p₁.2.1.2.1 + b • p₂.2.1.2.1) (a • p₁.2.1.2.2 + b • p₂.2.1.2.2)
  rw [hp₁.2.2.2, hp₂.2.2.2, fin_append_combo]

end VectorEpigraph

/-! ### 3. Composed Encoder–Decoder Epigraph Convexity and Tightness -/

section ComposedEncoderDecoder

variable {X H_enc : Type*} {k nMid : ℕ} {decWidth : Fin (k + 1) → ℕ}

/-- Coupled epigraph predicate composing an upstream vector-valued encoder relation `E_enc`
(producing intermediate vector `z : Fin nMid → ℝ`) with a downstream scalar `Ficnn` decoder `dec`
and output activation `ψ` (covering both `ψ = id` for linear output and `ψ = Real.softplus`). -/
def IsComposedEpigraph (E_enc : X → H_enc → (Fin nMid → ℝ) → Prop) (dec : Ficnn nMid 1 decWidth)
    (ψ : ℝ → ℝ) (x : X) (h : H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth) (y : ℝ) : Prop :=
  E_enc x h.1 h.2.1 ∧ dec.IsActEpigraphFeasible ψ h.2.1 h.2.2 y

theorem isComposedEpigraph_def (E_enc : X → H_enc → (Fin nMid → ℝ) → Prop)
    (dec : Ficnn nMid 1 decWidth) (ψ : ℝ → ℝ) (x : X)
    (h : H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth) (y : ℝ) :
    IsComposedEpigraph E_enc dec ψ x h y =
      (E_enc x h.1 h.2.1 ∧ dec.IsActEpigraphFeasible ψ h.2.1 h.2.2 y) := rfl

@[simp, grind =]
theorem isComposedEpigraph_iff (E_enc : X → H_enc → (Fin nMid → ℝ) → Prop)
    (dec : Ficnn nMid 1 decWidth) (ψ : ℝ → ℝ) (x : X)
    (h : H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth) (y : ℝ) :
    IsComposedEpigraph E_enc dec ψ x h y ↔
      E_enc x h.1 h.2.1 ∧ dec.IsActEpigraphFeasible ψ h.2.1 h.2.2 y := Iff.rfl

/-- Convexity of the coupled encoder–decoder epigraph feasible set whenever the encoder epigraph
set over `S` is convex and the decoder output activation `ψ` is convex on `ℝ`. -/
theorem convex_composedEpigraphSet [AddCommMonoid X] [SMul ℝ X]
    [AddCommMonoid H_enc] [SMul ℝ H_enc]
    {S : Set X} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop}
    (dec : Ficnn nMid 1 decWidth) {ψ : ℝ → ℝ}
    (hEnc : Convex ℝ {p : X × H_enc × (Fin nMid → ℝ) | p.1 ∈ S ∧ E_enc p.1 p.2.1 p.2.2})
    (hψ : ConvexOn ℝ Set.univ ψ) :
    Convex ℝ {p : X × (H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth) × ℝ |
      p.1 ∈ S ∧ IsComposedEpigraph E_enc dec ψ p.1 p.2.1 p.2.2} := by
  have hDec := dec.convex_actEpigraphSet convex_univ hψ
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have he := hEnc (x := (p₁.1, p₁.2.1.1, p₁.2.1.2.1)) ⟨hp₁.1, hp₁.2.1⟩
    (y := (p₂.1, p₂.2.1.1, p₂.2.1.2.1)) ⟨hp₂.1, hp₂.2.1⟩ ha hb hab
  have hd := hDec (x := (p₁.2.1.2.1, p₁.2.1.2.2, p₁.2.2)) ⟨Set.mem_univ _, hp₁.2.2⟩
    (y := (p₂.2.1.2.1, p₂.2.1.2.2, p₂.2.2)) ⟨Set.mem_univ _, hp₂.2.2⟩ ha hb hab
  exact ⟨he.1, he.2, hd.2⟩

/-- Composing any coordinatewise epigraph-dominated encoder `(f, E_enc, hFwd)` with a monotone
downstream ReLU `Ficnn` decoder (`IsNonnegWeights` and `IsNonnegInputWeights`) and a nondecreasing
output activation `ψ` yields a scalar epigraph-dominated surrogate. -/
theorem isEpigraphDominated_composed
    {f : X → Fin nMid → ℝ} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop} {hFwd : X → H_enc}
    (hdom : IsVecEpigraphDominated f E_enc hFwd) (dec : Ficnn nMid 1 decWidth)
    (hW : dec.IsNonnegWeights) (hS : dec.IsNonnegInputWeights) {ψ : ℝ → ℝ} (hψ : Monotone ψ) :
    IsEpigraphDominated (fun x ↦ ψ (dec.evalScalar Real.relu (f x)))
      (IsComposedEpigraph E_enc dec ψ)
      (fun x ↦ (hFwd x, f x, dec.evalHidden Real.relu (f x))) := by
  have hdec := dec.isEpigraphDominated_act hW hψ
  refine ⟨fun x ↦ ⟨hdom.fwd_mem x, hdec.fwd_mem (f x)⟩, fun x h y ⟨hE_enc, hDec⟩ ↦ ?_⟩
  have hfz : f x ≤ h.2.1 := fun j ↦ hdom.le_of_epigraph hE_enc j
  have hmono : dec.evalScalar Real.relu (f x) ≤ dec.evalScalar Real.relu h.2.1 := by
    rw [Ficnn.evalScalar_def, Ficnn.evalScalar_def]
    exact dec.monotone_eval hW hS Real.relu_mono hfz 0
  exact (hψ hmono).trans (hdec.le_of_epigraph hDec)

/-- Optimality tightness of the composed encoder–decoder epigraph relaxation under `0 < lam`:
at every optimal solution `(xOpt, hOpt, yOpt)`, the output activation inequality is binding, `yOpt`
equals the exact composed forward pass `ψ (dec.evalScalar Real.relu (f xOpt))`, the canonical
tightened tuple `(xOpt, (hFwd xOpt, f xOpt, dec.evalHidden Real.relu (f xOpt)), yOpt)` is optimal
with exact decoder ReLU activations, and `xOpt` minimizes the exact composed objective over `S`. -/
theorem composed_epigraph_tight_at_opt
    {f : X → Fin nMid → ℝ} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop} {hFwd : X → H_enc}
    (hdom : IsVecEpigraphDominated f E_enc hFwd) (dec : Ficnn nMid 1 decWidth)
    (hW : dec.IsNonnegWeights) (hS : dec.IsNonnegInputWeights) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    {S : Set X} {g : X → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : X} {hOpt : H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth} {yOpt : ℝ}
    (hx : xOpt ∈ S) (hfeas : IsComposedEpigraph E_enc dec ψ xOpt hOpt yOpt)
    (hmin : IsMinOn
      (fun p : X × (H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth) × ℝ ↦
        g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ IsComposedEpigraph E_enc dec ψ p.1 p.2.1 p.2.2} (xOpt, hOpt, yOpt)) :
    yOpt = ψ (dec.evalScalar Real.relu (f xOpt)) ∧
    yOpt = ψ (dec.epigraphOutput hOpt.2.1 hOpt.2.2 0) ∧
    dec.IsExactReluHidden (f xOpt) (dec.evalHidden Real.relu (f xOpt)) ∧
    IsMinOn
      (fun p : X × (H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState decWidth) × ℝ ↦
        g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ IsComposedEpigraph E_enc dec ψ p.1 p.2.1 p.2.2}
      (xOpt, (hFwd xOpt, f xOpt, dec.evalHidden Real.relu (f xOpt)),
        ψ (dec.evalScalar Real.relu (f xOpt))) ∧
    IsMinOn (fun x ↦ g x + lam * ψ (dec.evalScalar Real.relu (f x))) S xOpt := by
  obtain ⟨hy_eq, hmin_fwd, hmin_x⟩ :=
    singleSurrogate_epigraph_tight_at_opt hlam
      (isEpigraphDominated_composed hdom dec hW hS hψ) hx hfeas hmin
  have hdec_feas := (dec.isActEpigraphFeasible_iff ψ hOpt.2.1 hOpt.2.2 yOpt).mp hfeas.2
  have hfz : f xOpt ≤ hOpt.2.1 := fun j ↦ hdom.le_of_epigraph hfeas.1 j
  have hle_out : dec.evalScalar Real.relu (f xOpt) ≤ dec.epigraphOutput hOpt.2.1 hOpt.2.2 0 := by
    rw [Ficnn.evalScalar_def]
    exact (dec.monotone_eval hW hS Real.relu_mono hfz 0).trans
      (dec.eval_le_of_isEpigraphFeasible hW ⟨hdec_feas.1, rfl⟩ 0)
  have hbind : yOpt = ψ (dec.epigraphOutput hOpt.2.1 hOpt.2.2 0) :=
    le_antisymm (hy_eq.le.trans (hψ hle_out)) hdec_feas.2
  exact ⟨hy_eq, hbind, dec.isExactReluHidden_evalHidden (f xOpt), hmin_fwd, hmin_x⟩

/-! #### Specialization to Skip-Free PICNN (Type I and Type II) + `Real.softplus` -/

/-- Convexity of the coupled epigraph feasible set for any convex encoder composed with a
`PicnnGated` decoder and `Real.softplus` output activation at fixed auxiliary input `yAux`. -/
theorem convex_composed_picnnGated_softplus_set [AddCommMonoid X] [SMul ℝ X]
    [AddCommMonoid H_enc] [SMul ℝ H_enc] {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    {S : Set X} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop}
    (dec : PicnnGated nMid 1 hWidth vWidth) (σ₁ σ₃ : ℝ → ℝ) (yAux : Fin (vWidth 0) → ℝ)
    (hEnc : Convex ℝ {p : X × H_enc × (Fin nMid → ℝ) | p.1 ∈ S ∧ E_enc p.1 p.2.1 p.2.2}) :
    Convex ℝ {p : X × (H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState hWidth) × ℝ |
      p.1 ∈ S ∧ IsComposedEpigraph E_enc (dec.toFicnn σ₁ σ₃ yAux) Real.softplus p.1 p.2.1 p.2.2} :=
  convex_composedEpigraphSet (dec.toFicnn σ₁ σ₃ yAux) hEnc Real.convexOn_softplus

/-- Epigraph dominance for any coordinatewise epigraph-dominated encoder (e.g. concatenated
ICRNN + FICNN) composed with a skip-free `PicnnGated` decoder and `Real.softplus` output at fixed
auxiliary input `yAux`. -/
theorem isEpigraphDominated_composed_picnnGated_softplus
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    {f : X → Fin nMid → ℝ} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop} {hFwd : X → H_enc}
    (hdom : IsVecEpigraphDominated f E_enc hFwd)
    (dec : PicnnGated nMid 1 hWidth vWidth) {σ₁ σ₃ : ℝ → ℝ} (yAux : Fin (vWidth 0) → ℝ)
    (hW : dec.IsNonnegWeights) (hsf : dec.IsSkipFree) (hfirst : dec.IsNonnegFirstSkip)
    (hgate : ∀ j, 0 ≤ dec.evalFirstXGate yAux j) (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    IsEpigraphDominated (fun x ↦ Real.softplus (dec.evalScalar σ₁ Real.relu σ₃ (f x) yAux))
      (IsComposedEpigraph E_enc (dec.toFicnn σ₁ σ₃ yAux) Real.softplus)
      (fun x ↦ (hFwd x, f x, dec.evalHidden σ₁ Real.relu σ₃ (f x) yAux)) := by
  have hcomp := isEpigraphDominated_composed hdom (dec.toFicnn σ₁ σ₃ yAux)
    (PicnnGated.isNonnegWeights_toFicnn hW hσ₃)
    (PicnnGated.isNonnegInputWeights_toFicnn hsf hfirst hgate) Real.strictMono_softplus.monotone
  have hf_eq : (fun x ↦ Real.softplus (dec.evalScalar σ₁ Real.relu σ₃ (f x) yAux)) =
      (fun x ↦ Real.softplus ((dec.toFicnn σ₁ σ₃ yAux).evalScalar Real.relu (f x))) :=
    funext fun x ↦ by rw [dec.evalScalar_eq_toFicnn]
  have hh_eq : (fun x ↦ (hFwd x, f x, dec.evalHidden σ₁ Real.relu σ₃ (f x) yAux)) =
      (fun x ↦ (hFwd x, f x, (dec.toFicnn σ₁ σ₃ yAux).evalHidden Real.relu (f x))) :=
    funext fun x ↦ by
      congr 2; exact funext fun l ↦ dec.evalHidden_eq_toFicnn σ₁ Real.relu σ₃ (f x) yAux l
  rw [hf_eq, hh_eq]
  exact hcomp

/-- Convexity of the coupled epigraph feasible set for any convex encoder composed with a
`PicnnAdditive` decoder and `Real.softplus` output activation at fixed auxiliary input `yAux`. -/
theorem convex_composed_picnnAdditive_softplus_set [AddCommMonoid X] [SMul ℝ X]
    [AddCommMonoid H_enc] [SMul ℝ H_enc] {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    {S : Set X} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop}
    (dec : PicnnAdditive nMid 1 hWidth vWidth) (σ₁ : ℝ → ℝ) (yAux : Fin (vWidth 0) → ℝ)
    (hEnc : Convex ℝ {p : X × H_enc × (Fin nMid → ℝ) | p.1 ∈ S ∧ E_enc p.1 p.2.1 p.2.2}) :
    Convex ℝ {p : X × (H_enc × (Fin nMid → ℝ) × Ficnn.HiddenState hWidth) × ℝ |
      p.1 ∈ S ∧ IsComposedEpigraph E_enc (dec.toFicnn σ₁ yAux) Real.softplus p.1 p.2.1 p.2.2} :=
  convex_composedEpigraphSet (dec.toFicnn σ₁ yAux) hEnc Real.convexOn_softplus

/-- Epigraph dominance for any coordinatewise epigraph-dominated encoder (e.g. concatenated
ICRNN + FICNN) composed with a skip-free `PicnnAdditive` decoder and `Real.softplus` output at
fixed auxiliary input `yAux` (requiring no gate sign hypothesis). -/
theorem isEpigraphDominated_composed_picnnAdditive_softplus
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    {f : X → Fin nMid → ℝ} {E_enc : X → H_enc → (Fin nMid → ℝ) → Prop} {hFwd : X → H_enc}
    (hdom : IsVecEpigraphDominated f E_enc hFwd)
    (dec : PicnnAdditive nMid 1 hWidth vWidth) {σ₁ : ℝ → ℝ} (yAux : Fin (vWidth 0) → ℝ)
    (hW : dec.IsNonnegWeights) (hsf : dec.IsSkipFree) (hfirst : dec.IsNonnegFirstSkip) :
    IsEpigraphDominated (fun x ↦ Real.softplus (dec.evalScalar σ₁ Real.relu (f x) yAux))
      (IsComposedEpigraph E_enc (dec.toFicnn σ₁ yAux) Real.softplus)
      (fun x ↦ (hFwd x, f x, dec.evalHidden σ₁ Real.relu (f x) yAux)) := by
  have hcomp := isEpigraphDominated_composed hdom (dec.toFicnn σ₁ yAux)
    (PicnnAdditive.isNonnegWeights_toFicnn hW)
    (PicnnAdditive.isNonnegInputWeights_toFicnn hsf hfirst) Real.strictMono_softplus.monotone
  have hf_eq : (fun x ↦ Real.softplus (dec.evalScalar σ₁ Real.relu (f x) yAux)) =
      (fun x ↦ Real.softplus ((dec.toFicnn σ₁ yAux).evalScalar Real.relu (f x))) :=
    funext fun x ↦ by rw [dec.evalScalar_eq_toFicnn]
  have hh_eq : (fun x ↦ (hFwd x, f x, dec.evalHidden σ₁ Real.relu (f x) yAux)) =
      (fun x ↦ (hFwd x, f x, (dec.toFicnn σ₁ yAux).evalHidden Real.relu (f x))) :=
    funext fun x ↦ by
      congr 2; exact funext fun l ↦ dec.evalHidden_eq_toFicnn σ₁ Real.relu (f x) yAux l
  rw [hf_eq, hh_eq]
  exact hcomp

end ComposedEncoderDecoder

/-! ### 4. Sharpness Counterexample and Nontrivial `Fin 2` Witnesses -/

section Witnesses

private def compIdMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

private lemma compIdMat2_nonneg (i j : Fin 2) : 0 ≤ compIdMat2 i j := by
  simp only [compIdMat2, Matrix.of_apply]; split_ifs <;> norm_num

private lemma compIdMat2_mulVec (v : Fin 2 → ℝ) : compIdMat2 *ᵥ v = v := by
  funext i; fin_cases i <;> simp [compIdMat2, Matrix.mulVec, dotProduct]

private def compFin2Enc : Ficnn (k := 0) 2 2 (fun _ ↦ 2) where
  firstSkip := compIdMat2
  firstBias := 0
  interWeight := fun l ↦ Fin.elim0 l
  interSkip := fun l ↦ Fin.elim0 l
  interBias := fun l ↦ Fin.elim0 l
  outWeight := compIdMat2
  outSkip := 0
  outBias := 0

private lemma compFin2Enc_isNonnegWeights : compFin2Enc.IsNonnegWeights :=
  (Ficnn.isNonnegWeights_iff _).mpr ⟨fun l ↦ Fin.elim0 l, compIdMat2_nonneg⟩

private lemma compFin2Enc_eval (x : Fin 2 → ℝ) :
    compFin2Enc.eval Real.relu x = fun i ↦ Real.relu (x i) := by
  funext i
  rw [Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl, Ficnn.evalHidden_zero]
  simp [compFin2Enc, compIdMat2_mulVec]

private def compFin2NegSkipDec : Ficnn (k := 0) 2 1 (fun _ ↦ 2) where
  firstSkip := compIdMat2
  firstBias := 0
  interWeight := fun l ↦ Fin.elim0 l
  interSkip := fun l ↦ Fin.elim0 l
  interBias := fun l ↦ Fin.elim0 l
  outWeight := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  outSkip := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
  outBias := 0

private lemma compFin2NegSkipDec_isNonnegWeights : compFin2NegSkipDec.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]
  refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j <;> simp [compFin2NegSkipDec]

private lemma compFin2NegSkipDec_evalScalar (z : Fin 2 → ℝ) :
    compFin2NegSkipDec.evalScalar Real.relu z = Real.relu (z 1) - z 0 := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp [compFin2NegSkipDec, compIdMat2_mulVec, Matrix.mulVec, dotProduct]
  ring

/-- Sharpness counterexample on `Fin 2`: composing a nonnegative-weight ReLU `Ficnn` encoder `enc`
with a nonnegative-weight `Ficnn` decoder `dec` having `0 ≤ dec.firstSkip` and a single negative
skip weight `dec.outSkip 0 0 = -1` simultaneously breaks convexity of the composed forward map and
makes the coupled LP epigraph relaxation unbounded below at `x = 0` (even though the exact composed
forward pass is bounded below by `-1` on `[0, 1]²`). -/
theorem exists_neg_skip_decoder_breaks_convexity_and_tightness_fin2 :
    ∃ (enc : Ficnn (k := 0) 2 2 (fun _ ↦ 2)) (dec : Ficnn (k := 0) 2 1 (fun _ ↦ 2)),
      enc.IsNonnegWeights ∧ dec.IsNonnegWeights ∧ (∀ i j, 0 ≤ dec.firstSkip i j) ∧
      dec.outSkip 0 0 = -1 ∧
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ dec.evalScalar Real.relu (enc.eval Real.relu x)) ∧
      (∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        -1 ≤ dec.evalScalar Real.relu (enc.eval Real.relu x)) ∧
      (∀ M : ℝ, ∃ hEnc z hDec y,
        enc.IsEpigraphFeasible 0 hEnc z ∧ dec.IsEpigraphHidden z hDec ∧
        y = dec.epigraphOutput z hDec 0 ∧ y < M) := by
  refine ⟨compFin2Enc, compFin2NegSkipDec, compFin2Enc_isNonnegWeights,
    compFin2NegSkipDec_isNonnegWeights, compIdMat2_nonneg, by simp [compFin2NegSkipDec], ?_, ?_, ?_⟩
  · intro hconv
    let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let x₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [compFin2Enc_eval, compFin2NegSkipDec_evalScalar, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply, x₁, x₂, Fin.isValue, ↓reduceIte] at hineq
    norm_num [Real.relu_def] at hineq
  · intro x hx
    rw [compFin2Enc_eval, compFin2NegSkipDec_evalScalar, Real.relu_of_nonneg (hx 0).1]
    linarith [Real.relu_nonneg (Real.relu (x 1)), (hx 0).2]
  · intro M
    let t : ℝ := max 0 (1 - M)
    let z : Fin 2 → ℝ := fun i ↦ if i = 0 then t else 0
    let hEnc : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ ↦ z
    have ht0 : 0 ≤ t := le_max_left 0 (1 - M)
    have hEnc_feas : compFin2Enc.IsEpigraphFeasible 0 hEnc z := by
      rw [Ficnn.isEpigraphFeasible_iff, Ficnn.isEpigraphHidden_iff]
      refine ⟨⟨fun i ↦ ?_, fun l ↦ Fin.elim0 l, fun l i ↦ ?_⟩, ?_⟩
      · fin_cases i <;> simp [compFin2Enc, hEnc, z, ht0]
      · fin_cases l; fin_cases i <;> simp [hEnc, z, ht0]
      · funext i
        rw [Ficnn.epigraphOutput_apply, show Fin.last 0 = (0 : Fin 1) from rfl]
        simp [compFin2Enc, compIdMat2_mulVec, hEnc]
    refine ⟨hEnc, z, compFin2NegSkipDec.evalHidden Real.relu z,
      compFin2NegSkipDec.epigraphOutput z (compFin2NegSkipDec.evalHidden Real.relu z) 0,
      hEnc_feas, compFin2NegSkipDec.isEpigraphHidden_evalHidden z, rfl, ?_⟩
    rw [congrFun (compFin2NegSkipDec.epigraphOutput_evalHidden Real.relu z) 0,
      ← Ficnn.evalScalar_def, compFin2NegSkipDec_evalScalar]
    have hz1 : z 1 = 0 := by simp [z]
    have hz0 : z 0 = t := rfl
    rw [hz1, hz0, Real.relu_zero, zero_sub]
    linarith [le_max_right (0 : ℝ) (1 - M)]

/-- Positive witness for `IsVecEpigraphDominated` on the nontrivial carrier `Fin 2 → ℝ`. -/
theorem exists_isVecEpigraphDominated_fin2 :
    ∃ (f : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (E : (Fin 2 → ℝ) → Ficnn.HiddenState (k := 0) (fun _ ↦ 2) → (Fin 2 → ℝ) → Prop)
      (hFwd : (Fin 2 → ℝ) → Ficnn.HiddenState (k := 0) (fun _ ↦ 2)),
      IsVecEpigraphDominated f E hFwd ∧ f (fun i ↦ if i = 0 then 1 else 2) ≠ 0 := by
  refine ⟨compFin2Enc.eval Real.relu, compFin2Enc.IsEpigraphFeasible,
    compFin2Enc.evalHidden Real.relu,
    compFin2Enc.isVecEpigraphDominated_eval compFin2Enc_isNonnegWeights, fun h0 ↦ ?_⟩
  have hcoord := congrFun h0 0
  rw [compFin2Enc_eval] at hcoord
  norm_num [Real.relu_def] at hcoord

/-- Negative witness for `IsVecEpigraphDominated` on `Fin 2 → ℝ`: an unconstrained relation fails
coordinatewise dominance. -/
theorem exists_not_isVecEpigraphDominated_fin2 :
    ∃ (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (E : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)
      (hFwd : (Fin 2 → ℝ) → (Fin 2 → ℝ)), ¬ IsVecEpigraphDominated f E hFwd := by
  refine ⟨id, fun _ _ _ ↦ True, id, fun hdom ↦ ?_⟩
  have hle := hdom.le_of_epigraph (x := fun _ ↦ (1 : ℝ)) (h := 0) (z := 0) trivial 0
  norm_num at hle

/-- Positive and negative witnesses for `IsConcatEpigraph` on `Fin 2`. -/
theorem exists_isConcatEpigraph_and_not_fin2 :
    ∃ (enc : Ficnn (k := 0) 2 2 (fun _ ↦ 2)),
      enc.IsNonnegWeights ∧
      (∃ h z, IsConcatEpigraph enc.IsEpigraphFeasible enc.IsEpigraphFeasible 0 h z) ∧
      (∃ h z, ¬ IsConcatEpigraph enc.IsEpigraphFeasible enc.IsEpigraphFeasible 0 h z) := by
  have hdom := isVecEpigraphDominated_concat
    (compFin2Enc.isVecEpigraphDominated_eval compFin2Enc_isNonnegWeights)
    (compFin2Enc.isVecEpigraphDominated_eval compFin2Enc_isNonnegWeights)
  refine ⟨compFin2Enc, compFin2Enc_isNonnegWeights, ⟨_, _, hdom.fwd_mem 0⟩,
    ⟨((fun _ _ ↦ 0, fun _ _ ↦ 0), (0, 0)), fun _ ↦ 1, fun hcat ↦ ?_⟩⟩
  have h0 := congrFun hcat.2.2 (Fin.castAdd 2 (0 : Fin 2))
  simp only [Fin.append_left, Pi.zero_apply] at h0
  norm_num at h0

/-- Positive and negative witnesses for `IsComposedEpigraph` on `Fin 2`. -/
theorem exists_isComposedEpigraph_and_not_fin2 :
    ∃ (enc : Ficnn (k := 0) 2 2 (fun _ ↦ 2)) (dec : Ficnn (k := 0) 2 1 (fun _ ↦ 2)),
      enc.IsNonnegWeights ∧ dec.IsNonnegWeights ∧ dec.IsNonnegInputWeights ∧
      (∃ h y, IsComposedEpigraph enc.IsEpigraphFeasible dec Real.softplus 0 h y) ∧
      (∃ h, ¬ IsComposedEpigraph enc.IsEpigraphFeasible dec Real.softplus 0 h 0) := by
  let dec : Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
    { firstSkip := compIdMat2, firstBias := 0,
      interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l,
      interBias := fun l ↦ Fin.elim0 l,
      outWeight := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, outSkip := 0, outBias := 0 }
  have hW : dec.IsNonnegWeights := by
    rw [Ficnn.isNonnegWeights_iff]
    refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j <;> simp [dec]
  have hS : dec.IsNonnegInputWeights :=
    Ficnn.isNonnegInputWeights_of_isSkipFree
      ((Ficnn.isSkipFree_iff dec).mpr ⟨fun l ↦ Fin.elim0 l, rfl⟩) compIdMat2_nonneg
  have hdom_sp := isEpigraphDominated_composed
    (compFin2Enc.isVecEpigraphDominated_eval compFin2Enc_isNonnegWeights)
    dec hW hS Real.strictMono_softplus.monotone
  refine ⟨compFin2Enc, dec, compFin2Enc_isNonnegWeights, hW, hS, ⟨_, _, hdom_sp.fwd_mem 0⟩,
    ⟨(compFin2Enc.evalHidden Real.relu 0, compFin2Enc.eval Real.relu 0,
      dec.evalHidden Real.relu (compFin2Enc.eval Real.relu 0)), fun hfeas ↦ ?_⟩⟩
  have hsp := ((dec.isActEpigraphFeasible_iff ..).mp hfeas.2).2
  linarith [Real.softplus_pos (dec.epigraphOutput (compFin2Enc.eval Real.relu 0)
    (dec.evalHidden Real.relu (compFin2Enc.eval Real.relu 0)) 0)]

/-- Positive and negative witnesses for `PicnnGated` and `PicnnAdditive` LP and `Real.softplus`
epigraph feasibility on `Fin 2`. -/
theorem exists_picnn_epigraph_witnesses_fin2 :
    ∃ (net : PicnnAdditive (k := 0) 2 1 (fun _ ↦ 2) (fun _ ↦ 2)),
      net.IsNonnegWeights ∧
      (∃ h z, net.IsEpigraphFeasible Real.relu 0 0 h z) ∧
      (∃ h z, ¬ net.IsEpigraphFeasible Real.relu 0 0 h z) ∧
      (∃ h t, net.IsActEpigraphFeasible Real.relu Real.softplus 0 0 h t) ∧
      (∃ h, ¬ net.IsActEpigraphFeasible Real.relu Real.softplus 0 0 h 0) ∧
      (∃ h z, net.toPicnnGated.IsEpigraphFeasible Real.relu Real.relu 0 0 h z) ∧
      (∃ h z, ¬ net.toPicnnGated.IsEpigraphFeasible Real.relu Real.relu 0 0 h z) ∧
      (∃ h t, net.toPicnnGated.IsActEpigraphFeasible Real.relu Real.relu Real.softplus 0 0 h t) ∧
      (∃ h,
        ¬ net.toPicnnGated.IsActEpigraphFeasible Real.relu Real.relu Real.softplus 0 0 h 0) := by
  let net : PicnnAdditive (k := 0) 2 1 (fun _ ↦ 2) (fun _ ↦ 2) :=
    { auxWeight := fun _ ↦ 0, auxBias := fun _ ↦ 0,
      firstSkip := compIdMat2, firstAuxToHid := 0, firstBias := 0,
      interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l,
      interAuxToHid := fun l ↦ Fin.elim0 l, interBias := fun l ↦ Fin.elim0 l,
      outWeight := Matrix.of fun _ j ↦ if j = 0 then 1 else 0,
      outSkip := 0, outAuxToHid := 0, outBias := 0 }
  have hW : net.IsNonnegWeights := by
    rw [PicnnAdditive.isNonnegWeights_iff]
    refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j <;> simp [net]
  have hWg : net.toPicnnGated.IsNonnegWeights := hW
  have hdomA := net.isEpigraphDominated_softplus (σ₁ := Real.relu) 0 hW
  have hdomG := net.toPicnnGated.isEpigraphDominated_softplus
    (σ₁ := Real.relu) (σ₃ := Real.relu) 0 hWg Real.relu_nonneg
  refine ⟨net, hW,
    ⟨_, _, (net.isEpigraphDominated_evalScalar (σ₁ := Real.relu) 0 hW).fwd_mem 0⟩,
    ⟨fun _ _ ↦ -1, 0, fun hf ↦ ?_⟩,
    ⟨_, _, hdomA.fwd_mem 0⟩,
    ⟨net.evalHidden Real.relu Real.relu 0 0, fun hf ↦ ?_⟩,
    ⟨_, _, (net.toPicnnGated.isEpigraphDominated_evalScalar
      (σ₁ := Real.relu) (σ₃ := Real.relu) 0 hWg Real.relu_nonneg).fwd_mem 0⟩,
    ⟨fun _ _ ↦ -1, 0, fun hf ↦ ?_⟩,
    ⟨_, _, hdomG.fwd_mem 0⟩,
    ⟨net.toPicnnGated.evalHidden Real.relu Real.relu Real.relu 0 0, fun hf ↦ ?_⟩⟩
  · have hnn := (((net.toFicnn Real.relu 0).isEpigraphHidden_iff ..).mp
      (((net.toFicnn Real.relu 0).isEpigraphFeasible_iff ..).mp
        ((net.isEpigraphFeasible_iff ..).mp hf)).1).2.2 0 0
    norm_num at hnn
  · have hsp := (((net.toFicnn Real.relu 0).isActEpigraphFeasible_iff ..).mp
      ((net.isActEpigraphFeasible_iff ..).mp hf)).2
    linarith [Real.softplus_pos ((net.toFicnn Real.relu 0).epigraphOutput 0
      (net.evalHidden Real.relu Real.relu 0 0) 0)]
  · have hnn := (((net.toPicnnGated.toFicnn Real.relu Real.relu 0).isEpigraphHidden_iff ..).mp
      (((net.toPicnnGated.toFicnn Real.relu Real.relu 0).isEpigraphFeasible_iff ..).mp
        ((net.toPicnnGated.isEpigraphFeasible_iff ..).mp hf)).1).2.2 0 0
    norm_num at hnn
  · have hsp := (((net.toPicnnGated.toFicnn Real.relu Real.relu 0).isActEpigraphFeasible_iff ..).mp
      ((net.toPicnnGated.isActEpigraphFeasible_iff ..).mp hf)).2
    linarith [Real.softplus_pos ((net.toPicnnGated.toFicnn Real.relu Real.relu 0).epigraphOutput 0
      (net.toPicnnGated.evalHidden Real.relu Real.relu Real.relu 0 0) 0)]

end Witnesses

end Optimization
