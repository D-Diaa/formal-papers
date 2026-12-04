module

public import PaperLib.Optimization.Control.SymbolicControl.Defs

import PaperLib.Data.EReal.Lattice

/-!
# Simulation Transfer, Partial Input Minimization, and Q-Learning Cut Refinement

Transfer principles, projection closure, and Benders-type cut refinement for Bellman-like
extended-real value/Q-functions and control Lyapunov functions on discrete-time control automata:

1. **Prefix monotonicity from Bellman subsolutions**: multi-step concatenation of
   `PaperLib.Dynamics.qFromValue` (`PaperLib.Dynamics.qFromValue_append`) and prefix monotonicity
   `PaperLib.Dynamics.IsBellmanLikeQ (PaperLib.Dynamics.qFromValue S c V)` whenever `V` is
   Bellman-like (`PaperLib.Dynamics.IsBellmanLikeValue.isBellmanLikeQ_qFromValue`).
2. **Pullback of Bellman-like value functions across alternating simulations**: transfer of
   Bellman subsolutions from `S₂` to `S₁` along functional enabled alternating simulations
   (`PaperLib.Dynamics.isBellmanLikeValue_comp_of_isEnabledAltSim`,
   `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isEnabledAltSim_graph`,
   `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isAltSim_of_isNonblocking`), together with a
   concrete finite deterministic counterexample on `Bool` showing sharpness of enabledness
   (`PaperLib.Dynamics.exists_isAltSim_not_isBellmanLikeValue_comp`).
3. **Pullback of control Lyapunov functions across alternating simulations**: transfer of control
   Lyapunov functions from `S₁` to `S₂` along inverse-functional enabled alternating simulations
   (`PaperLib.Dynamics.isControlLyapunovOn_comp_of_isEnabledAltSim`,
   `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isEnabledAltSim_graph`,
   `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isAltSim_of_isNonblocking`), together with a
   concrete finite deterministic counterexample on `Unit` showing sharpness of enabledness
   (`PaperLib.Dynamics.exists_isAltSim_not_isControlLyapunovOn_comp`).
4. **Partial input minimization over product control alphabets**: length-matched infimization
   `PaperLib.Dynamics.partialMinQ` over second-component control words and preservation of prefix
   monotonicity (`PaperLib.Dynamics.IsBellmanLikeQ.partialMinQ`).
5. **Horizon-`k` Q-learning cut refinement**: unconditional closure of
   `PaperLib.Dynamics.IsRecursiveQFrom` under binary suprema
   (`PaperLib.Dynamics.IsRecursiveQFrom.sup`) and preservation of both
   `PaperLib.Dynamics.IsRecursiveQFrom` and `PaperLib.Dynamics.IsBellmanLikeQ` under single-cut
   and finite-list cut refinements (`PaperLib.Dynamics.isRecursiveQFrom_sup_qExtendFrom`,
   `PaperLib.Dynamics.isBellmanLikeQ_sup_qExtendFrom`,
   `PaperLib.Dynamics.isRecursiveQFrom_foldr_sup_qExtendFrom`,
   `PaperLib.Dynamics.isBellmanLikeQ_foldr_sup_qExtendFrom`).

## Main definitions

- `PaperLib.Dynamics.partialMinQ`.

## Main results

- `PaperLib.Dynamics.qFromValue_append`,
  `PaperLib.Dynamics.IsBellmanLikeValue.isBellmanLikeQ_qFromValue`.
- `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isEnabledAltSim`,
  `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isEnabledAltSim_graph`,
  `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isAltSim_of_isNonblocking`,
  `PaperLib.Dynamics.exists_isAltSim_not_isBellmanLikeValue_comp`.
- `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isEnabledAltSim`,
  `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isEnabledAltSim_graph`,
  `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isAltSim_of_isNonblocking`,
  `PaperLib.Dynamics.exists_isAltSim_not_isControlLyapunovOn_comp`.
- `PaperLib.Dynamics.partialMinQ_def`, `PaperLib.Dynamics.partialMinQ_apply`,
  `PaperLib.Dynamics.partialMinQ_nil`, `PaperLib.Dynamics.partialMinQ_le_of_length_eq`,
  `PaperLib.Dynamics.partialMinQ_mono`, `PaperLib.Dynamics.IsBellmanLikeQ.partialMinQ`.
- `PaperLib.Dynamics.IsRecursiveQFrom.sup`,
  `PaperLib.Dynamics.isRecursiveQFrom_sup_qExtendFrom`,
  `PaperLib.Dynamics.isBellmanLikeQ_sup_qExtendFrom`,
  `PaperLib.Dynamics.le_foldr_sup_qExtendFrom`,
  `PaperLib.Dynamics.isRecursiveQFrom_foldr_sup_qExtendFrom`,
  `PaperLib.Dynamics.isBellmanLikeQ_foldr_sup_qExtendFrom`.

## References

* M. L. Puterman, *Markov Decision Processes*, John Wiley & Sons, 1994,
  doi:10.1002/9780470316887.
* F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, doi:10.1017/9781139061759.
* G. Pola, A. Girard, P. Tabuada, *Approximately bisimilar symbolic models for nonlinear control
  systems*, Automatica, 2008, doi:10.1016/j.automatica.2008.02.021.
* M. Zamani, P. Mohajerin Esfahani, R. Majumdar, A. Abate, J. Lygeros, *Symbolic Control of
  Stochastic Systems via Approximately Bisimilar Finite Abstractions*, IEEE Transactions on
  Automatic Control, 2014, doi:10.1109/tac.2014.2351652.
* G. Reissig, A. Weber, M. Rungger, *Feedback Refinement Relations for the Synthesis of Symbolic
  Controllers*, IEEE Transactions on Automatic Control, 2016, doi:10.1109/tac.2016.2593947.
* Y. Gilpin, V. Kurtz, H. Lin, *A Smooth Robustness Measure of Signal Temporal Logic for Symbolic
  Control*, IEEE Control Systems Letters, 2020, doi:10.1109/lcsys.2020.3001875.
-/

public section

namespace PaperLib.Dynamics

/-! ### Private extended-real and list helpers -/

section Helpers

private lemma qFromValue_singleton_of_nonempty {X U : Type*} {S : ControlAutomaton X U}
    {c : X → U → ℝ} {V : X → EReal} {x : X} {u : U} (h : (S.post u x).Nonempty) :
    qFromValue S c V x [u] = (c x u : EReal) + sSup (V '' S.post u x) := by
  rw [qFromValue_singleton, ite_eq_right h.ne_empty]

private lemma sSup_image_sup {α : Type*} (f g : α → EReal) (s : Set α) :
    sSup ((fun x ↦ f x ⊔ g x) '' s) = sSup (f '' s) ⊔ sSup (g '' s) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact sup_le_sup (le_sSup (Set.mem_image_of_mem f hx))
      (le_sSup (Set.mem_image_of_mem g hx))
  · refine sup_le ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_sup_left.trans (le_sSup (Set.mem_image_of_mem (fun y ↦ f y ⊔ g y) hx))
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_sup_right.trans (le_sSup (Set.mem_image_of_mem (fun y ↦ f y ⊔ g y) hx))

private lemma coe_add_sup (r : ℝ) (a b : EReal) :
    (r : EReal) + (a ⊔ b) = ((r : EReal) + a) ⊔ ((r : EReal) + b) := by
  simpa only [EReal.addLeftCoeOrderIso_apply] using
    (EReal.addLeftCoeOrderIso r).map_sup a b

private lemma list_take_zip {V U : Type*} (vs : List V) (us : List U) (k : ℕ) :
    (vs.zip us).take k = (vs.take k).zip (us.take k) := by
  induction vs generalizing us k with
  | nil => simp
  | cons v vs' ih =>
    cases us with
    | nil => simp
    | cons u us' =>
      cases k with
      | zero => simp
      | succ k' => simp [ih]

end Helpers

/-! ### Bellman-like Q-functions from Bellman-like value functions -/

section BellmanLikeQFromValue

variable {X U : Type*}

/-- Dynamic-programming concatenation law for `PaperLib.Dynamics.qFromValue`: backing up `V` along
`u₁ ++ u₂` coincides with backing up `fun z ↦ qFromValue S c V z u₂` along `u₁`. -/
theorem qFromValue_append (S : ControlAutomaton X U) (c : X → U → ℝ)
    (V : X → EReal) (x : X) (u₁ u₂ : List U) :
    qFromValue S c V x (u₁ ++ u₂) =
      qFromValue S c (fun z ↦ qFromValue S c V z u₂) x u₁ := by
  induction u₁ generalizing x with
  | nil => rw [List.nil_append, qFromValue_nil]
  | cons u rest ih =>
    rw [List.cons_append]
    by_cases hpost : S.post u x = ∅
    · rw [qFromValue_cons_of_empty hpost, qFromValue_cons_of_empty hpost]
    · have hne : (S.post u x).Nonempty := Set.nonempty_iff_ne_empty.mpr hpost
      rw [qFromValue_cons_of_nonempty hne, qFromValue_cons_of_nonempty hne]
      congr 2
      ext y
      simp only [Set.mem_image]
      exact exists_congr fun x' ↦ and_congr_right fun _ ↦ by rw [ih x']

/-- If `V` is a Bellman-like value function for `(S, c)`, then its finite-horizon worst-case
Q-function `qFromValue S c V` is Bellman-like (prefix-monotone). -/
theorem IsBellmanLikeValue.isBellmanLikeQ_qFromValue {S : ControlAutomaton X U}
    {c : X → U → ℝ} {V : X → EReal} (hV : IsBellmanLikeValue S c V) :
    IsBellmanLikeQ (qFromValue S c V) := by
  rw [isBellmanLikeQ_iff_snoc]
  intro x us u'
  induction us generalizing x with
  | nil =>
    rw [List.nil_append, qFromValue_nil]
    have hx := isBellmanLikeValue_iff.mp hV x
    rw [bellmanOp_apply] at hx
    exact hx.trans (iInf_le _ u')
  | cons u rest ih =>
    rw [List.cons_append]
    by_cases hpost : S.post u x = ∅
    · rw [qFromValue_cons_of_empty hpost, qFromValue_cons_of_empty hpost]
    · have hne : (S.post u x).Nonempty := Set.nonempty_iff_ne_empty.mpr hpost
      rw [qFromValue_cons_of_nonempty hne, qFromValue_cons_of_nonempty hne,
        EReal.add_le_add_iff_coe_left]
      refine sSup_le ?_
      rintro _ ⟨x', hx', rfl⟩
      exact (ih x').trans (le_sSup (Set.mem_image_of_mem _ hx'))

end BellmanLikeQFromValue

/-! ### Pullback of Bellman-like value functions across alternating simulations -/

section BellmanTransfer

variable {X₁ U₁ X₂ U₂ : Type*}

/-- Bellman subsolution transfer across a functional enabled alternating simulation: if `R` is an
enabled alternating simulation from `S₁` to `S₂` equal to the graph `x₂ = r x₁` and `c₂ ≤ c₁` on
`altSimExt S₁ S₂ R`, then pulling back a Bellman-like value function `V₂` for `(S₂, c₂)` along `r`
yields a Bellman-like value function `fun x₁ ↦ V₂ (r x₁)` for `(S₁, c₁)`. -/
theorem isBellmanLikeValue_comp_of_isEnabledAltSim
    {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {c₁ : X₁ → U₁ → ℝ} {c₂ : X₂ → U₂ → ℝ} {R : X₁ → X₂ → Prop}
    {r : X₁ → X₂} {V₂ : X₂ → EReal}
    (hR : IsEnabledAltSim S₁ S₂ R)
    (hr : ∀ x₁ x₂, R x₁ x₂ ↔ x₂ = r x₁)
    (hc : ∀ ⦃x₁ x₂ u₁ u₂⦄, altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁)
    (hV₂ : IsBellmanLikeValue S₂ c₂ V₂) :
    IsBellmanLikeValue S₁ c₁ (fun x₁ ↦ V₂ (r x₁)) := by
  rw [isBellmanLikeValue_iff]
  intro x₁
  rw [bellmanOp_apply]
  refine le_iInf fun u₁ ↦ ?_
  by_cases hpost₁ : S₁.post u₁ x₁ = ∅
  · rw [qFromValue_cons_of_empty hpost₁]
    exact le_top
  · have hne₁ : (S₁.post u₁ x₁).Nonempty := Set.nonempty_iff_ne_empty.mpr hpost₁
    have hrx : R x₁ (r x₁) := (hr x₁ (r x₁)).mpr rfl
    rcases isEnabledAltSim_iff.mp hR hrx u₁ hne₁ with ⟨u₂, hne₂, hext⟩
    have hbell₂ : V₂ (r x₁) ≤ qFromValue S₂ c₂ V₂ (r x₁) [u₂] := by
      have hx₂ := isBellmanLikeValue_iff.mp hV₂ (r x₁)
      rw [bellmanOp_apply] at hx₂
      exact hx₂.trans (iInf_le _ u₂)
    rw [qFromValue_singleton_of_nonempty hne₂] at hbell₂
    rw [qFromValue_singleton_of_nonempty hne₁]
    refine hbell₂.trans (add_le_add (EReal.coe_le_coe_iff.mpr (hc hext)) ?_)
    refine sSup_le ?_
    rintro _ ⟨x₂', hx₂', rfl⟩
    rcases altSimExt_iff.mp hext x₂' hx₂' with ⟨x₁', hx₁', hr'⟩
    have hx₂'_eq : x₂' = r x₁' := (hr x₁' x₂').mp hr'
    rw [hx₂'_eq]
    exact le_sSup (Set.mem_image_of_mem (fun z₁ ↦ V₂ (r z₁)) hx₁')

/-- Graph specialization of `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isEnabledAltSim` when the
enabled alternating simulation is given directly as `fun x₁ x₂ ↦ x₂ = r x₁`. -/
theorem isBellmanLikeValue_comp_of_isEnabledAltSim_graph
    {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {c₁ : X₁ → U₁ → ℝ} {c₂ : X₂ → U₂ → ℝ} {r : X₁ → X₂} {V₂ : X₂ → EReal}
    (hR : IsEnabledAltSim S₁ S₂ (fun x₁ x₂ ↦ x₂ = r x₁))
    (hc : ∀ ⦃x₁ x₂ u₁ u₂⦄,
      altSimExt S₁ S₂ (fun x₁ x₂ ↦ x₂ = r x₁) x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁)
    (hV₂ : IsBellmanLikeValue S₂ c₂ V₂) :
    IsBellmanLikeValue S₁ c₁ (fun x₁ ↦ V₂ (r x₁)) :=
  isBellmanLikeValue_comp_of_isEnabledAltSim hR (fun _ _ ↦ Iff.rfl) hc hV₂

/-- Nonblocking corollary of `PaperLib.Dynamics.isBellmanLikeValue_comp_of_isEnabledAltSim`: when
`S₂` is nonblocking, any unrestricted functional alternating simulation `IsAltSim S₁ S₂ R`
transfers Bellman-like value functions from `S₂` to `S₁`. -/
theorem isBellmanLikeValue_comp_of_isAltSim_of_isNonblocking
    {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {c₁ : X₁ → U₁ → ℝ} {c₂ : X₂ → U₂ → ℝ} {R : X₁ → X₂ → Prop}
    {r : X₁ → X₂} {V₂ : X₂ → EReal}
    (hR : IsAltSim S₁ S₂ R) (hnb₂ : S₂.IsNonblocking)
    (hr : ∀ x₁ x₂, R x₁ x₂ ↔ x₂ = r x₁)
    (hc : ∀ ⦃x₁ x₂ u₁ u₂⦄, altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁)
    (hV₂ : IsBellmanLikeValue S₂ c₂ V₂) :
    IsBellmanLikeValue S₁ c₁ (fun x₁ ↦ V₂ (r x₁)) :=
  isBellmanLikeValue_comp_of_isEnabledAltSim
    (hR.isEnabledAltSim_of_isNonblocking hnb₂) hr hc hV₂

/-- Sharpness of enabledness for Bellman subsolution transfer: there exist finite deterministic
automata `S₁, S₂` on `Bool` and `Unit` related by a functional unrestricted alternating simulation
with zero stage costs and a Bellman-like value function `V₂` for `S₂` whose pullback fails to be
Bellman-like for `S₁`. -/
theorem exists_isAltSim_not_isBellmanLikeValue_comp :
    ∃ (S₁ S₂ : ControlAutomaton Bool Unit) (c₁ c₂ : Bool → Unit → ℝ)
      (r : Bool → Bool) (V₂ : Bool → EReal),
      S₁.IsDeterministic ∧
      S₂.IsDeterministic ∧
      IsAltSim S₁ S₂ (fun x₁ x₂ ↦ x₂ = r x₁) ∧
      (∀ ⦃x₁ x₂ u₁ u₂⦄,
        altSimExt S₁ S₂ (fun x₁ x₂ ↦ x₂ = r x₁) x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁) ∧
      IsBellmanLikeValue S₂ c₂ V₂ ∧
      ¬ IsBellmanLikeValue S₁ c₁ (fun x₁ ↦ V₂ (r x₁)) := by
  let S₁ : ControlAutomaton Bool Unit := ⟨fun _ _ ↦ {x' | x' = false}⟩
  let S₂ : ControlAutomaton Bool Unit := ⟨fun x _ ↦ {x' | x = false ∧ x' = false}⟩
  let c₀ : Bool → Unit → ℝ := fun _ _ ↦ 0
  let V₂ : Bool → EReal := fun b ↦ if b then 1 else 0
  have hpost₁ : ∀ x u, S₁.post u x = {false} := by
    intro x u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
    simp [S₁]
  have hpost₂_true : ∀ u, S₂.post u true = ∅ := by
    intro u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
    simp [S₂]
  have hpost₂_false : ∀ u, S₂.post u false = {false} := by
    intro u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
    simp [S₂]
  refine ⟨S₁, S₂, c₀, c₀, id, V₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ControlAutomaton.isDeterministic_iff]
    intro x u
    rw [hpost₁ x u]
    exact Set.subsingleton_singleton
  · rw [ControlAutomaton.isDeterministic_iff]
    intro x u
    cases x
    · rw [hpost₂_false u]; exact Set.subsingleton_singleton
    · rw [hpost₂_true u]; exact Set.subsingleton_empty
  · rw [isAltSim_iff]
    intro x₁ x₂ _ _
    refine ⟨(), altSimExt_iff.mpr ?_⟩
    intro x₂' hx₂'
    have hstep₂ : x₂ = false ∧ x₂' = false := by
      simpa [S₂, ControlAutomaton.mk_step] using ControlAutomaton.mem_post_iff.mp hx₂'
    exact ⟨false, by simp [hpost₁], hstep₂.2⟩
  · intro _ _ _ _ _
    exact le_rfl
  · rw [isBellmanLikeValue_iff]
    intro b
    rw [bellmanOp_apply]
    refine le_iInf fun u ↦ ?_
    cases b
    · rw [qFromValue_cons_of_eq_singleton (hpost₂_false u), qFromValue_nil]
      simp [c₀, V₂]
    · rw [qFromValue_cons_of_empty (hpost₂_true u)]
      exact le_top
  · intro hbad
    have htrue := isBellmanLikeValue_iff.mp hbad true
    rw [bellmanOp_apply] at htrue
    have hle : V₂ true ≤ qFromValue S₁ c₀ (fun x₁ ↦ V₂ x₁) true [()] :=
      htrue.trans (iInf_le _ ())
    rw [qFromValue_cons_of_eq_singleton (hpost₁ true ()), qFromValue_nil] at hle
    simp only [c₀, V₂, ↓reduceIte, EReal.coe_zero, zero_add] at hle
    exact not_le_of_gt zero_lt_one hle

end BellmanTransfer

/-! ### Pullback of control Lyapunov functions across alternating simulations -/

section LyapunovTransfer

variable {X₁ U₁ X₂ U₂ : Type*}

/-- Control Lyapunov transfer across an inverse-functional enabled alternating simulation: if `R`
is an enabled alternating simulation from `S₁` to `S₂` equal to `x₁ = r x₂` and `c₂ ≤ c₁` on
`altSimExt S₁ S₂ R`, then pulling back a control Lyapunov function `L₁` for `(S₁, c₁)` on `Xf₁`
yields a control Lyapunov function `fun x₂ ↦ L₁ (r x₂)` for `(S₂, c₂)` on `r ⁻¹' Xf₁`. -/
theorem isControlLyapunovOn_comp_of_isEnabledAltSim
    {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {c₁ : X₁ → U₁ → ℝ} {c₂ : X₂ → U₂ → ℝ} {R : X₁ → X₂ → Prop}
    {r : X₂ → X₁} {Xf₁ : Set X₁} {L₁ : X₁ → EReal}
    (hR : IsEnabledAltSim S₁ S₂ R)
    (hr : ∀ x₁ x₂, R x₁ x₂ ↔ x₁ = r x₂)
    (hc : ∀ ⦃x₁ x₂ u₁ u₂⦄, altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁)
    (hL₁ : IsControlLyapunovOn S₁ c₁ Xf₁ L₁) :
    IsControlLyapunovOn S₂ c₂ (r ⁻¹' Xf₁) (fun x₂ ↦ L₁ (r x₂)) := by
  rcases isControlLyapunovOn_iff.mp hL₁ with ⟨hoff₁, hon₁⟩
  rw [isControlLyapunovOn_iff]
  refine ⟨fun x₂ hx₂ ↦ hoff₁ (r x₂) hx₂, fun x₂ hx₂ ↦ ?_⟩
  rcases hon₁ (r x₂) hx₂ with ⟨hbot, htop, u₁, hu₁⟩
  refine ⟨hbot, htop, ?_⟩
  have hne₁ : (S₁.post u₁ (r x₂)).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun hempty ↦ htop ?_
    rw [qFromValue_cons_of_empty hempty, top_le_iff] at hu₁
    exact hu₁
  have hrx : R (r x₂) x₂ := (hr (r x₂) x₂).mpr rfl
  rcases isEnabledAltSim_iff.mp hR hrx u₁ hne₁ with ⟨u₂, hne₂, hext⟩
  refine ⟨u₂, ?_⟩
  rw [qFromValue_singleton_of_nonempty hne₂]
  rw [qFromValue_singleton_of_nonempty hne₁] at hu₁
  refine (add_le_add (EReal.coe_le_coe_iff.mpr (hc hext)) ?_).trans hu₁
  refine sSup_le ?_
  rintro _ ⟨x₂', hx₂', rfl⟩
  rcases altSimExt_iff.mp hext x₂' hx₂' with ⟨x₁', hx₁', hr'⟩
  have hx₁'_eq : x₁' = r x₂' := (hr x₁' x₂').mp hr'
  dsimp only
  rw [← hx₁'_eq]
  exact le_sSup (Set.mem_image_of_mem L₁ hx₁')

/-- Graph specialization of `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isEnabledAltSim` when
the enabled alternating simulation is given directly as `fun x₁ x₂ ↦ x₁ = r x₂`. -/
theorem isControlLyapunovOn_comp_of_isEnabledAltSim_graph
    {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {c₁ : X₁ → U₁ → ℝ} {c₂ : X₂ → U₂ → ℝ} {r : X₂ → X₁}
    {Xf₁ : Set X₁} {L₁ : X₁ → EReal}
    (hR : IsEnabledAltSim S₁ S₂ (fun x₁ x₂ ↦ x₁ = r x₂))
    (hc : ∀ ⦃x₁ x₂ u₁ u₂⦄,
      altSimExt S₁ S₂ (fun x₁ x₂ ↦ x₁ = r x₂) x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁)
    (hL₁ : IsControlLyapunovOn S₁ c₁ Xf₁ L₁) :
    IsControlLyapunovOn S₂ c₂ (r ⁻¹' Xf₁) (fun x₂ ↦ L₁ (r x₂)) :=
  isControlLyapunovOn_comp_of_isEnabledAltSim hR (fun _ _ ↦ Iff.rfl) hc hL₁

/-- Nonblocking corollary of `PaperLib.Dynamics.isControlLyapunovOn_comp_of_isEnabledAltSim`: when
`S₂` is nonblocking, any unrestricted inverse-functional alternating simulation `IsAltSim S₁ S₂ R`
transfers control Lyapunov functions from `S₁` to `S₂`. -/
theorem isControlLyapunovOn_comp_of_isAltSim_of_isNonblocking
    {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {c₁ : X₁ → U₁ → ℝ} {c₂ : X₂ → U₂ → ℝ} {R : X₁ → X₂ → Prop}
    {r : X₂ → X₁} {Xf₁ : Set X₁} {L₁ : X₁ → EReal}
    (hR : IsAltSim S₁ S₂ R) (hnb₂ : S₂.IsNonblocking)
    (hr : ∀ x₁ x₂, R x₁ x₂ ↔ x₁ = r x₂)
    (hc : ∀ ⦃x₁ x₂ u₁ u₂⦄, altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁)
    (hL₁ : IsControlLyapunovOn S₁ c₁ Xf₁ L₁) :
    IsControlLyapunovOn S₂ c₂ (r ⁻¹' Xf₁) (fun x₂ ↦ L₁ (r x₂)) :=
  isControlLyapunovOn_comp_of_isEnabledAltSim
    (hR.isEnabledAltSim_of_isNonblocking hnb₂) hr hc hL₁

/-- Sharpness of enabledness for control Lyapunov transfer: there exist finite deterministic
automata `S₁, S₂` on `Unit` related by an inverse-functional unrestricted alternating simulation
with zero stage costs and a control Lyapunov function `L₁` for `S₁` whose pullback fails to be a
control Lyapunov function for `S₂`. -/
theorem exists_isAltSim_not_isControlLyapunovOn_comp :
    ∃ (S₁ S₂ : ControlAutomaton Unit Unit) (c₁ c₂ : Unit → Unit → ℝ)
      (r : Unit → Unit) (Xf₁ : Set Unit) (L₁ : Unit → EReal),
      S₁.IsDeterministic ∧
      S₂.IsDeterministic ∧
      IsAltSim S₁ S₂ (fun x₁ x₂ ↦ x₁ = r x₂) ∧
      (∀ ⦃x₁ x₂ u₁ u₂⦄,
        altSimExt S₁ S₂ (fun x₁ x₂ ↦ x₁ = r x₂) x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁) ∧
      IsControlLyapunovOn S₁ c₁ Xf₁ L₁ ∧
      ¬ IsControlLyapunovOn S₂ c₂ (r ⁻¹' Xf₁) (fun x₂ ↦ L₁ (r x₂)) := by
  let S₁ : ControlAutomaton Unit Unit := ⟨fun _ _ ↦ Set.univ⟩
  let S₂ : ControlAutomaton Unit Unit := ⟨fun _ _ ↦ ∅⟩
  let c₀ : Unit → Unit → ℝ := fun _ _ ↦ 0
  have hpost₁ : ∀ x u, S₁.post u x = {()} := by
    intro x u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
    simp [S₁]
  have hpost₂ : ∀ x u, S₂.post u x = ∅ := by
    intro x u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
  refine ⟨S₁, S₂, c₀, c₀, id, Set.univ, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ControlAutomaton.isDeterministic_iff]
    intro _ _
    exact Set.subsingleton_of_subsingleton
  · rw [ControlAutomaton.isDeterministic_iff]
    intro _ _
    exact Set.subsingleton_of_subsingleton
  · rw [isAltSim_iff]
    intro _ _ _ _
    refine ⟨(), altSimExt_iff.mpr ?_⟩
    intro x₂' hx₂'
    rw [hpost₂] at hx₂'
    exact False.elim hx₂'
  · intro _ _ _ _ _
    exact le_rfl
  · rw [isControlLyapunovOn_iff]
    refine ⟨fun _ hx ↦ False.elim (hx (Set.mem_univ _)), fun x _ ↦ ?_⟩
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, (), ?_⟩
    rw [qFromValue_cons_of_eq_singleton (hpost₁ x ()), qFromValue_nil]
    simp [c₀]
  · intro hbad
    rcases isControlLyapunovOn_iff.mp hbad with ⟨_, hon⟩
    rcases hon () (Set.mem_univ _) with ⟨_, _, u, hu⟩
    rw [qFromValue_cons_of_empty (hpost₂ () u), top_le_iff] at hu
    exact EReal.zero_ne_top hu

end LyapunovTransfer

/-! ### Partial input minimization over product control alphabets -/

section PartialMinQ

variable {X V U : Type*}

/-- Partial input minimization of a product-alphabet Q-function `Q : X → List (V × U) → EReal`
over second-component input words `us : List U` matching the horizon `us.length = vs.length`. -/
noncomputable def partialMinQ (Q : X → List (V × U) → EReal) (x : X) (vs : List V) : EReal :=
  sInf ((fun us : List U ↦ Q x (vs.zip us)) '' {us : List U | us.length = vs.length})

/-- Function-level definitional identity for `PaperLib.Dynamics.partialMinQ`. -/
theorem partialMinQ_def (Q : X → List (V × U) → EReal) :
    partialMinQ Q = fun x vs ↦
      sInf ((fun us : List U ↦ Q x (vs.zip us)) '' {us : List U | us.length = vs.length}) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.partialMinQ`. -/
lemma partialMinQ_apply (Q : X → List (V × U) → EReal) (x : X) (vs : List V) :
    partialMinQ Q x vs =
      sInf ((fun us : List U ↦ Q x (vs.zip us)) '' {us : List U | us.length = vs.length}) := by
  rfl

/-- At the empty input word `[]`, `PaperLib.Dynamics.partialMinQ Q x []` equals `Q x []`. -/
@[simp, grind =]
lemma partialMinQ_nil (Q : X → List (V × U) → EReal) (x : X) :
    partialMinQ Q x [] = Q x [] := by
  rw [partialMinQ_apply]
  have hset : {us : List U | us.length = ([] : List V).length} = {[]} := by
    ext us
    simp
  rw [hset, Set.image_singleton, sInf_singleton]
  rfl

/-- Any control word `us : List U` of length `vs.length` upper-bounds `partialMinQ Q x vs`. -/
theorem partialMinQ_le_of_length_eq {Q : X → List (V × U) → EReal}
    {x : X} {vs : List V} {us : List U} (h : us.length = vs.length) :
    partialMinQ Q x vs ≤ Q x (vs.zip us) := by
  rw [partialMinQ_apply]
  exact sInf_le (Set.mem_image_of_mem _ h)

/-- Pointwise monotonicity of `PaperLib.Dynamics.partialMinQ` with respect to `Q₁ ≤ Q₂`. -/
theorem partialMinQ_mono {Q₁ Q₂ : X → List (V × U) → EReal}
    (hQ : ∀ x w, Q₁ x w ≤ Q₂ x w) (x : X) (vs : List V) :
    partialMinQ Q₁ x vs ≤ partialMinQ Q₂ x vs := by
  rw [partialMinQ_apply]
  refine le_sInf ?_
  rintro _ ⟨us, hus, rfl⟩
  exact (partialMinQ_le_of_length_eq hus).trans (hQ x (vs.zip us))

/-- Partial input minimization preserves prefix monotonicity
(`PaperLib.Dynamics.IsBellmanLikeQ`). -/
theorem IsBellmanLikeQ.partialMinQ {Q : X → List (V × U) → EReal}
    (hQ : IsBellmanLikeQ Q) : IsBellmanLikeQ (partialMinQ Q) := by
  rw [isBellmanLikeQ_iff]
  intro k l hkl x vs hvs
  rw [partialMinQ_apply (Q := Q) x vs]
  refine le_sInf ?_
  rintro _ ⟨us, hus, rfl⟩
  have hus_eq : us.length = vs.length := hus
  have hus_len : (us.take k).length = (vs.take k).length := by
    simp [hus_eq]
  have hzip_len : (vs.zip us).length = l := by
    simp [hus_eq, hvs]
  calc
    PaperLib.Dynamics.partialMinQ Q x (vs.take k)
      ≤ Q x ((vs.take k).zip (us.take k)) := partialMinQ_le_of_length_eq hus_len
    _ = Q x ((vs.zip us).take k) := by rw [list_take_zip]
    _ ≤ Q x (vs.zip us) := isBellmanLikeQ_iff.mp hQ hkl x (vs.zip us) hzip_len

end PartialMinQ

/-! ### Horizon-`k` Q-learning cut refinement without determinism -/

section CutRefinement

variable {X U : Type*}

/-- Pointwise binary suprema preserve `PaperLib.Dynamics.IsRecursiveQFrom` unconditionally (for
arbitrary, possibly nondeterministic or blocking control automata). -/
theorem IsRecursiveQFrom.sup {S : ControlAutomaton X U} {c : X → U → ℝ} {k : ℕ}
    {Q₁ Q₂ : X → List U → EReal}
    (h₁ : IsRecursiveQFrom S c k Q₁) (h₂ : IsRecursiveQFrom S c k Q₂) :
    IsRecursiveQFrom S c k (fun x us ↦ Q₁ x us ⊔ Q₂ x us) := by
  rw [isRecursiveQFrom_iff]
  intro x u us hus
  rw [isRecursiveQFrom_iff.mp h₁ x u us hus, isRecursiveQFrom_iff.mp h₂ x u us hus]
  by_cases hpost : S.post u x = ∅
  · simp [hpost]
  · simp only [hpost, ↓reduceIte]
    rw [← coe_add_sup, ← sSup_image_sup]

/-- Taking the pointwise supremum with a horizon-`k` recursive extension `qExtendFrom S c k Q₀`
preserves `PaperLib.Dynamics.IsRecursiveQFrom S c k`. -/
theorem isRecursiveQFrom_sup_qExtendFrom {S : ControlAutomaton X U} {c : X → U → ℝ}
    {k : ℕ} {Q Q₀ : X → List U → EReal} (hrec : IsRecursiveQFrom S c k Q) :
    IsRecursiveQFrom S c k (fun x us ↦ Q x us ⊔ qExtendFrom S c k Q₀ x us) :=
  hrec.sup (isRecursiveQFrom_qExtendFrom S c k Q₀)

/-- Horizon-`k` cut refinement preserves prefix monotonicity: if `Q` is Bellman-like and recursive
from horizon `k`, and `Q₀` satisfies `Q₀ x us ≤ bellmanOpQ Q x us` on words of length `k`, then
`fun x us ↦ Q x us ⊔ qExtendFrom S c k Q₀ x us` is Bellman-like (without requiring determinism). -/
theorem isBellmanLikeQ_sup_qExtendFrom {S : ControlAutomaton X U} {c : X → U → ℝ}
    {k : ℕ} {Q Q₀ : X → List U → EReal} (hQ : IsBellmanLikeQ Q)
    (hrec : IsRecursiveQFrom S c k Q)
    (hcut : ∀ x us, us.length = k → Q₀ x us ≤ bellmanOpQ Q x us) :
    IsBellmanLikeQ (fun x us ↦ Q x us ⊔ qExtendFrom S c k Q₀ x us) := by
  let Qhat : X → List U → EReal := fun x us ↦ Q x us ⊔ qExtendFrom S c k Q₀ x us
  have hrec_hat : IsRecursiveQFrom S c k Qhat := isRecursiveQFrom_sup_qExtendFrom hrec
  rw [isBellmanLikeQ_iff_snoc]
  intro x us u'
  change Qhat x us ≤ Qhat x (us ++ [u'])
  induction us generalizing x with
  | nil =>
    by_cases hk : k = 0
    · have hlen : ([] : List U).length = k := hk.symm
      have hQ₀ : Q₀ x [] ≤ Q x ([] ++ [u']) := by
        have hbell := hcut x [] hlen
        rw [bellmanOpQ_apply] at hbell
        exact hbell.trans (iInf_le _ u')
      have hQ_step : Q x [] ≤ Q x ([] ++ [u']) := isBellmanLikeQ_iff_snoc.mp hQ x [] u'
      have hsup : Qhat x [] ≤ Q x ([] ++ [u']) := by
        dsimp only [Qhat]
        rw [qExtendFrom_of_length_eq hlen]
        exact sup_le hQ_step hQ₀
      exact hsup.trans le_sup_left
    · have hlt : ([] : List U).length < k := Nat.pos_of_ne_zero hk
      have hQ_step : Q x [] ≤ Q x ([] ++ [u']) := isBellmanLikeQ_iff_snoc.mp hQ x [] u'
      have hsup : Qhat x [] = Q x [] := by
        dsimp only [Qhat]
        rw [qExtendFrom_of_length_lt hlt, sup_bot_eq]
      rw [hsup]
      exact hQ_step.trans le_sup_left
  | cons u rest ih =>
    rcases lt_trichotomy (u :: rest).length k with hlt | heq | hgt
    · have hQ_step : Q x (u :: rest) ≤ Q x ((u :: rest) ++ [u']) :=
        isBellmanLikeQ_iff_snoc.mp hQ x (u :: rest) u'
      have hsup : Qhat x (u :: rest) = Q x (u :: rest) := by
        dsimp only [Qhat]
        rw [qExtendFrom_of_length_lt hlt, sup_bot_eq]
      rw [hsup]
      exact hQ_step.trans le_sup_left
    · have hQ₀ : Q₀ x (u :: rest) ≤ Q x ((u :: rest) ++ [u']) := by
        have hbell := hcut x (u :: rest) heq
        rw [bellmanOpQ_apply] at hbell
        exact hbell.trans (iInf_le _ u')
      have hQ_step : Q x (u :: rest) ≤ Q x ((u :: rest) ++ [u']) :=
        isBellmanLikeQ_iff_snoc.mp hQ x (u :: rest) u'
      have hsup : Qhat x (u :: rest) ≤ Q x ((u :: rest) ++ [u']) := by
        dsimp only [Qhat]
        rw [qExtendFrom_of_length_eq heq]
        exact sup_le hQ_step hQ₀
      exact hsup.trans le_sup_left
    · have hle : k ≤ rest.length := Nat.lt_succ_iff.mp hgt
      have hle' : k ≤ (rest ++ [u']).length := by
        rw [List.length_append]
        exact hle.trans (Nat.le_add_right _ _)
      rw [List.cons_append, isRecursiveQFrom_iff.mp hrec_hat x u rest hle,
        isRecursiveQFrom_iff.mp hrec_hat x u (rest ++ [u']) hle']
      by_cases hpost : S.post u x = ∅
      · simp [hpost]
      · simp only [hpost, ↓reduceIte, EReal.add_le_add_iff_coe_left]
        refine sSup_le ?_
        rintro _ ⟨x', hx', rfl⟩
        exact (ih x').trans (le_sSup (Set.mem_image_of_mem _ hx'))

/-- Folding a finite list of horizon-`k` cut extensions above `Q` dominates `Q` pointwise. -/
theorem le_foldr_sup_qExtendFrom (S : ControlAutomaton X U) (c : X → U → ℝ) (k : ℕ)
    (Q : X → List U → EReal) (cuts : List (X → List U → EReal)) (x : X) (us : List U) :
    Q x us ≤
      (cuts.foldr (fun Q₀ Qacc x' us' ↦ Qacc x' us' ⊔ qExtendFrom S c k Q₀ x' us') Q) x us := by
  induction cuts with
  | nil => exact le_rfl
  | cons Q₀ rest ih => exact ih.trans le_sup_left

/-- Folding any finite list of horizon-`k` cut extensions preserves
`PaperLib.Dynamics.IsRecursiveQFrom`. -/
theorem isRecursiveQFrom_foldr_sup_qExtendFrom {S : ControlAutomaton X U} {c : X → U → ℝ}
    {k : ℕ} {Q : X → List U → EReal} (cuts : List (X → List U → EReal))
    (hrec : IsRecursiveQFrom S c k Q) :
    IsRecursiveQFrom S c k
      (cuts.foldr (fun Q₀ Qacc x us ↦ Qacc x us ⊔ qExtendFrom S c k Q₀ x us) Q) := by
  induction cuts with
  | nil => exact hrec
  | cons Q₀ rest ih => exact isRecursiveQFrom_sup_qExtendFrom ih

/-- Multi-cut invariance of `PaperLib.Dynamics.IsBellmanLikeQ`: folding any finite list of
horizon-`k` cuts each bounded by `bellmanOpQ Q` preserves prefix monotonicity. -/
theorem isBellmanLikeQ_foldr_sup_qExtendFrom {S : ControlAutomaton X U} {c : X → U → ℝ}
    {k : ℕ} {Q : X → List U → EReal} (cuts : List (X → List U → EReal))
    (hQ : IsBellmanLikeQ Q) (hrec : IsRecursiveQFrom S c k Q)
    (hcuts : ∀ Q₀ ∈ cuts, ∀ x us, us.length = k → Q₀ x us ≤ bellmanOpQ Q x us) :
    IsBellmanLikeQ
      (cuts.foldr (fun Q₀ Qacc x us ↦ Qacc x us ⊔ qExtendFrom S c k Q₀ x us) Q) := by
  induction cuts with
  | nil => exact hQ
  | cons Q₀ rest ih =>
    have hrest_mem : ∀ Q₁ ∈ rest, ∀ x us, us.length = k → Q₁ x us ≤ bellmanOpQ Q x us :=
      fun Q₁ hmem ↦ hcuts Q₁ (List.mem_cons_of_mem Q₀ hmem)
    refine isBellmanLikeQ_sup_qExtendFrom (ih hrest_mem)
      (isRecursiveQFrom_foldr_sup_qExtendFrom rest hrec) ?_
    intro x us hus
    exact (hcuts Q₀ List.mem_cons_self x us hus).trans
      (bellmanOpQ_mono (le_foldr_sup_qExtendFrom S c k Q rest) x us)

/-- Concrete positive benchmark on `Fin 2`: exhibits a non-identity map `r : Fin 2 → Fin 2`
(`Fin.rev`), a concrete two-input automaton `S₁ : ControlAutomaton (Fin 2) Bool`, an abstract
nonblocking automaton `S₂ : ControlAutomaton (Fin 2) Unit`, a nonconstant Bellman-like value
function `V₂` transferred to `S₁`, and a horizon-`0` cut refinement strictly tightening
`qFromValue S₁ c₁ 0` while preserving `IsBellmanLikeQ` and `IsRecursiveQFrom`. -/
private theorem exists_fin2_bellmanLikeValue_transfer_and_cut_refinement :
    ∃ (S₁ : ControlAutomaton (Fin 2) Bool) (S₂ : ControlAutomaton (Fin 2) Unit)
      (c₁ : Fin 2 → Bool → ℝ) (c₂ : Fin 2 → Unit → ℝ)
      (r : Fin 2 → Fin 2) (V₂ : Fin 2 → EReal) (Q₀ : Fin 2 → List Bool → EReal),
      r ≠ id ∧
      S₂.IsNonblocking ∧
      IsAltSim S₁ S₂ (fun x₁ x₂ ↦ x₂ = r x₁) ∧
      (∀ ⦃x₁ x₂ u₁ u₂⦄,
        altSimExt S₁ S₂ (fun x₁ x₂ ↦ x₂ = r x₁) x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁) ∧
      IsBellmanLikeValue S₂ c₂ V₂ ∧
      IsBellmanLikeValue S₁ c₁ (fun x₁ ↦ V₂ (r x₁)) ∧
      V₂ (r 0) ≠ V₂ (r 1) ∧
      IsBellmanLikeQ
        (fun x us ↦ qFromValue S₁ c₁ 0 x us ⊔ qExtendFrom S₁ c₁ 0 Q₀ x us) ∧
      IsRecursiveQFrom S₁ c₁ 0
        (fun x us ↦ qFromValue S₁ c₁ 0 x us ⊔ qExtendFrom S₁ c₁ 0 Q₀ x us) ∧
      qFromValue S₁ c₁ 0 0 [] <
        (qFromValue S₁ c₁ 0 0 [] ⊔ qExtendFrom S₁ c₁ 0 Q₀ 0 []) := by
  let S₁ : ControlAutomaton (Fin 2) Bool := ⟨fun _ _ ↦ {x' | x' = 1}⟩
  let S₂ : ControlAutomaton (Fin 2) Unit := ⟨fun _ _ ↦ {x' | x' = 0}⟩
  let c₁ : Fin 2 → Bool → ℝ := fun _ u ↦ if u then 2 else 1
  let c₂ : Fin 2 → Unit → ℝ := fun _ _ ↦ 1
  let V₂ : Fin 2 → EReal := fun x ↦ if x = 1 then 1 else 0
  let Q₀ : Fin 2 → List Bool → EReal := fun _ _ ↦ 1
  have hpost₁ : ∀ x u, S₁.post u x = {1} := by
    intro x u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
    simp [S₁]
  have hpost₂ : ∀ x u, S₂.post u x = {0} := by
    intro x u
    ext x'
    rw [ControlAutomaton.mem_post_iff]
    simp [S₂]
  have hnb₂ : S₂.IsNonblocking := by
    rw [ControlAutomaton.isNonblocking_iff]
    intro x u
    rw [hpost₂ x u]
    exact Set.singleton_nonempty 0
  have halt : IsAltSim S₁ S₂ (fun x₁ x₂ ↦ x₂ = Fin.rev x₁) := by
    rw [isAltSim_iff]
    intro x₁ x₂ _ _
    refine ⟨(), altSimExt_iff.mpr ?_⟩
    intro x₂' hx₂'
    rw [hpost₂] at hx₂'
    rw [Set.mem_singleton_iff.mp hx₂']
    exact ⟨1, by simp [hpost₁], rfl⟩
  have hcost : ∀ ⦃x₁ x₂ u₁ u₂⦄,
      altSimExt S₁ S₂ (fun x₁ x₂ ↦ x₂ = Fin.rev x₁) x₁ x₂ u₁ u₂ → c₂ x₂ u₂ ≤ c₁ x₁ u₁ := by
    intro _ _ u₁ _ _
    cases u₁ <;> norm_num [c₁, c₂]
  have hV₂ : IsBellmanLikeValue S₂ c₂ V₂ := by
    rw [isBellmanLikeValue_iff]
    intro x
    rw [bellmanOp_apply]
    refine le_iInf fun u ↦ ?_
    rw [qFromValue_cons_of_eq_singleton (hpost₂ x u), qFromValue_nil]
    by_cases hx : x = 1
    · subst hx; simp [c₂, V₂]
    · simp only [hx, ↓reduceIte, c₂, V₂, (by decide : (0 : Fin 2) ≠ 1), EReal.coe_one, add_zero]
      exact zero_le_one
  have hzero : IsBellmanLikeValue S₁ c₁ 0 := by
    rw [isBellmanLikeValue_iff]
    intro x
    rw [bellmanOp_apply]
    refine le_iInf fun u ↦ ?_
    rw [qFromValue_cons_of_eq_singleton (hpost₁ x u), qFromValue_nil]
    simp only [Pi.zero_apply, add_zero, EReal.coe_nonneg]
    cases u <;> norm_num [c₁]
  have hcut : ∀ x (us : List Bool),
      us.length = 0 → Q₀ x us ≤ bellmanOpQ (qFromValue S₁ c₁ 0) x us := by
    intro x us hus
    rw [List.length_eq_zero_iff.mp hus, bellmanOpQ_qFromValue_nil, bellmanOp_apply]
    refine le_iInf fun u ↦ ?_
    rw [qFromValue_cons_of_eq_singleton (hpost₁ x u), qFromValue_nil]
    simp only [Q₀, Pi.zero_apply, add_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
    cases u <;> norm_num [c₁]
  refine ⟨S₁, S₂, c₁, c₂, Fin.rev, V₂, Q₀, ?_, hnb₂, halt, hcost, hV₂,
    isBellmanLikeValue_comp_of_isAltSim_of_isNonblocking halt hnb₂ (fun _ _ ↦ Iff.rfl) hcost hV₂,
    ?_,
    isBellmanLikeQ_sup_qExtendFrom hzero.isBellmanLikeQ_qFromValue
      (isRecursiveQFrom_qFromValue S₁ c₁ 0) hcut,
    isRecursiveQFrom_sup_qExtendFrom (isRecursiveQFrom_qFromValue S₁ c₁ 0),
    ?_⟩
  · intro hrev
    have h0 : Fin.rev (0 : Fin 2) = id 0 := congrFun hrev 0
    revert h0
    decide
  · have hrev0 : Fin.rev (0 : Fin 2) = 1 := by decide
    have hrev1 : Fin.rev (1 : Fin 2) = 0 := by decide
    rw [hrev0, hrev1]
    simp only [V₂, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
    exact one_ne_zero
  · rw [qFromValue_nil, qExtendFrom_of_length_eq List.length_nil]
    simp only [Pi.zero_apply, Q₀, zero_le_one, sup_of_le_right]
    exact zero_lt_one

end CutRefinement

end PaperLib.Dynamics
