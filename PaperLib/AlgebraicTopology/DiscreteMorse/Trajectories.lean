module

public import PaperLib.AlgebraicTopology.DiscreteMorse.FormanVectorField
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Trajectory Reversal, Incidence Weights, and Critical Chains

Reversal bijections between `V`-trajectories and co-`V`-trajectories, finiteness of trajectory
and co-trajectory spaces for gradient vector fields on finite simplicial complexes, signed
incidence coefficients `[σ : τ]`, trajectory weights, and critical / co-critical chains in
`TauCeti.OrderedSimplicialChain`.

## Main declarations

- `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.toCoVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.toVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.toCoVTrajectoryEquiv`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.reverseWithPair`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.closedToVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.closedToCoVTrajectory`:
  explicit reversal maps and bijections between `V`-trajectories and co-`V`-trajectories.
- `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.no_closed_coVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.co_beta_injective`,
  `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.finite_vTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.finite_coVTrajectory`:
  acyclicity of co-trajectories and finiteness of `V`- and co-`V`-trajectories on finite
  complexes.
- `AbstractSimplicialComplex.incidence`,
  `AbstractSimplicialComplex.incidence_eq_boundaryCell`,
  `AbstractSimplicialComplex.incidence_sq_eq_one`,
  `AbstractSimplicialComplex.incidence_int_cast`: signed simplicial incidence coefficients.
- `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.weight_trans`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.toCoVTrajectory_weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.reverseWithPair_weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.closedToVTrajectory_weight`:
  signed trajectory weights and reversal weight identities.
- `PreAbstractSimplicialComplex.FormanVectorField.criticalChain`,
  `PreAbstractSimplicialComplex.FormanVectorField.coCriticalChain`: critical and co-critical
  chains associated with a gradient discrete vector field on a finite simplicial complex.
-/

@[expose] public section

noncomputable section

open Finset

namespace PreAbstractSimplicialComplex.FormanVectorField

section Reversal

variable {ι : Type*} {K : _root_.PreAbstractSimplicialComplex ι}
  {V : K.FormanVectorField} {q : ℕ}

/-- Reverse the interior of a positive-length `(q + 1)`-dimensional `V`-trajectory
`σ₀ ⊃ α₀ ≺ σ₁ ⊃ ... ⊃ α_{r-1} ≺ σ_r` to a `q`-dimensional co-`V`-trajectory
`α_{r-1} ⊂ σ_{r-1} ≻ α_{r-2} ⊂ ... ≻ α₀` of length `r - 1`. -/
def VTrajectory.toCoVTrajectory (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    V.CoVTrajectory q where
  len := P.len - 1
  beta i := P.alpha ⟨P.len - 1 - i, by have := i.isLt; omega⟩
  tau i := P.beta ⟨P.len - 1 - i, by have := i.isLt; omega⟩
  beta_mem i := P.alpha_mem _
  tau_mem i := P.beta_mem _
  paired i := by
    have hi := i.isLt
    have hlt2 : P.len - 2 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - 1 - (i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 2 - (i : ℕ), hlt2⟩ from Fin.ext (by simp only [Fin.val_succ]; omega),
      show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 2 - (i : ℕ), hlt2⟩ : Fin P.len).succ from
        Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact P.paired ⟨P.len - 2 - (i : ℕ), hlt2⟩
  facet i := by
    have hi := i.isLt
    have hlt1 : P.len - 1 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - 1 - (i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 1 - (i : ℕ), hlt1⟩ from Fin.ext (by simp only [Fin.val_castSucc]),
      show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
    exact P.facet ⟨P.len - 1 - (i : ℕ), hlt1⟩
  ne_step i := by
    have hi := i.isLt
    have hlt1 : P.len - 1 - (i : ℕ) < P.len := by omega
    have hlt2 : P.len - 2 - (i : ℕ) < P.len := by omega
    intro heq
    have hcast : (⟨P.len - 1 - (i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 1 - (i : ℕ), hlt1⟩ := Fin.ext (by simp only [Fin.val_castSucc])
    have hsucc : (⟨P.len - 1 - (i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 2 - (i : ℕ), hlt2⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hcast, hsucc] at heq
    have hp1 : (P.alpha ⟨P.len - 1 - (i : ℕ), hlt1⟩,
        P.beta (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).succ) ∈ V.pairs :=
      P.paired ⟨P.len - 1 - (i : ℕ), hlt1⟩
    rw [heq] at hp1
    have hb := V.pairUp_unique hp1 (P.paired ⟨P.len - 2 - (i : ℕ), hlt2⟩)
    rw [show (⟨P.len - 2 - (i : ℕ), hlt2⟩ : Fin P.len).succ =
        (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hb
    exact P.ne_step ⟨P.len - 1 - (i : ℕ), hlt1⟩ hb.symm

@[simp] theorem VTrajectory.toCoVTrajectory_len (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    (P.toCoVTrajectory hlen).len = P.len - 1 := rfl

theorem VTrajectory.toCoVTrajectory_init (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    (P.toCoVTrajectory hlen).init = P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ := rfl

theorem VTrajectory.toCoVTrajectory_term (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    (P.toCoVTrajectory hlen).term = P.alpha ⟨0, hlen⟩ := by
  rw [CoVTrajectory.term_def]; dsimp only [toCoVTrajectory]
  exact congrArg P.alpha (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Extend and reverse a `q`-dimensional co-`V`-trajectory `Q` (from `α` to `β`) into a
`(q + 1)`-dimensional `V`-trajectory from `σ` to `η` whenever `(α, η) ∈ V.pairs`, `β ⊂ σ`, and
`σ` differs from the adjacent `(q + 1)`-face (`Q.tau (last)` if `Q.len > 0`, else `η`). -/
def CoVTrajectory.toVTrajectory (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2)
    (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    V.VTrajectory (q + 1) where
  len := Q.len + 1
  beta i := if hi0 : (i : ℕ) = 0 then σ
    else if hil : (i : ℕ) = Q.len + 1 then η
    else Q.tau ⟨Q.len - i, by have := i.isLt; omega⟩
  alpha i := Q.beta ⟨Q.len - i, by have := i.isLt; omega⟩
  beta_mem i := by
    have := i.isLt
    split_ifs with hi0 hil
    · exact ⟨hσ, hσc⟩
    · refine ⟨V.upper_mem hpair, ?_⟩
      have h1 := V.card_add_one_of_mem hpair
      have h2 := (Q.beta_mem 0).2
      rw [CoVTrajectory.init_def] at h1
      omega
    · exact Q.tau_mem _
  alpha_mem i := Q.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with hl
    · rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) = 0 from Fin.ext (by simp; omega)]
      exact hpair
    · have hlt : Q.len - 1 - (i : ℕ) < Q.len := by omega
      rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
          (⟨Q.len - 1 - (i : ℕ), hlt⟩ : Fin Q.len).succ from
          Fin.ext (by simp only [Fin.val_succ]; omega),
        show (⟨Q.len - ((i : ℕ) + 1), by omega⟩ : Fin Q.len) =
          ⟨Q.len - 1 - (i : ℕ), hlt⟩ from Fin.ext (by simp; omega)]
      exact Q.paired ⟨Q.len - 1 - (i : ℕ), hlt⟩
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    split_ifs with h0 hl
    · rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) = Fin.last Q.len from
        Fin.ext (by simp only [Fin.val_last]; omega)]
      exact hfac
    · omega
    · have hlt : Q.len - (i : ℕ) < Q.len := by omega
      rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
          (⟨Q.len - (i : ℕ), hlt⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
      exact Q.facet ⟨Q.len - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h1 h2 h3
    · have hle : ¬ 0 < Q.len := by omega
      rw [dite_eq_right hle] at hne; exact hne
    · have hpos : 0 < Q.len := by omega
      rw [dite_eq_left hpos] at hne
      rw [show (⟨Q.len - ((i : ℕ) + 1), by omega⟩ : Fin Q.len) =
          ⟨Q.len - 1, Nat.sub_lt hpos zero_lt_one⟩ from Fin.ext (by simp; omega)]
      exact hne
    · omega
    · omega
    · have hpos : 0 < Q.len := by omega
      intro heq
      have htau0 : (⟨Q.len - (i : ℕ), by omega⟩ : Fin Q.len) = ⟨0, hpos⟩ :=
        Fin.ext (by simp; omega)
      rw [htau0] at heq
      have hp0 := Q.paired ⟨0, hpos⟩
      rw [heq] at hp0
      have hbeq := V.pairUp_inj hp0 hpair
      rw [Q.init_def, show (0 : Fin (Q.len + 1)) =
          (⟨0, hpos⟩ : Fin Q.len).castSucc from rfl] at hbeq
      exact Q.ne_step ⟨0, hpos⟩ hbeq.symm
    · intro heq
      have hlt1 : Q.len - (i : ℕ) < Q.len := by omega
      have hlt2 : Q.len - ((i : ℕ) + 1) < Q.len := by omega
      have hp1 := Q.paired ⟨Q.len - (i : ℕ), hlt1⟩
      rw [heq] at hp1
      have hbeq := V.pairUp_inj hp1 (Q.paired ⟨Q.len - ((i : ℕ) + 1), hlt2⟩)
      rw [show (⟨Q.len - ((i : ℕ) + 1), hlt2⟩ : Fin Q.len).succ =
          (⟨Q.len - (i : ℕ), hlt1⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hbeq
      exact Q.ne_step ⟨Q.len - (i : ℕ), hlt1⟩ hbeq.symm

@[simp] theorem CoVTrajectory.toVTrajectory_len (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2) (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    (Q.toVTrajectory hσ hσc hpair hfac hne).len = Q.len + 1 := rfl

theorem CoVTrajectory.toVTrajectory_init (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2) (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    (Q.toVTrajectory hσ hσc hpair hfac hne).init = σ := rfl

theorem CoVTrajectory.toVTrajectory_term (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2) (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    (Q.toVTrajectory hσ hσc hpair hfac hne).term = η := by
  rw [VTrajectory.term_def]; dsimp only [toVTrajectory]
  have h1 : ((Fin.last (Q.len + 1) : Fin ((Q.len + 1) + 1)) : ℕ) ≠ 0 := by
    simp only [Fin.val_last]; omega
  have h2 : ((Fin.last (Q.len + 1) : Fin ((Q.len + 1) + 1)) : ℕ) = Q.len + 1 := Fin.val_last _
  rw [dite_eq_right h1, dite_eq_left h2]

/-- Bijection between positive-length `(q + 1)`-dimensional `V`-trajectories from `σ` to `η` and
`q`-dimensional co-`V`-trajectories from `α` (the partner of `η`) to a facet of `σ`. -/
def VTrajectory.toCoVTrajectoryEquiv (V : K.FormanVectorField) {q : ℕ}
    {σ α η : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = q + 2)
    (hpair : (α, η) ∈ V.pairs) :
    {P : V.VTrajectory (q + 1) // 0 < P.len ∧ P.init = σ ∧ P.term = η} ≃
      {Q : V.CoVTrajectory q // Q.init = α ∧ Q.term ⊂ σ ∧
        (if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η)} where
  toFun P :=
    ⟨P.1.toCoVTrajectory P.2.1,
      by
        have hp := P.1.paired ⟨P.1.len - 1, Nat.sub_lt P.2.1 zero_lt_one⟩
        have hterm : P.1.beta (⟨P.1.len - 1, Nat.sub_lt P.2.1 zero_lt_one⟩ : Fin P.1.len).succ =
            η := by
          have h1 : (⟨P.1.len - 1, Nat.sub_lt P.2.1 zero_lt_one⟩ : Fin P.1.len).succ =
              Fin.last P.1.len := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
          rw [h1, ← P.1.term_def]; exact P.2.2.2
        rw [hterm] at hp
        exact V.pairDown_unique hp hpair,
      by
        have hfac : P.1.alpha ⟨0, P.2.1⟩ ⊂ P.1.beta (⟨0, P.2.1⟩ : Fin P.1.len).castSucc :=
          P.1.facet ⟨0, P.2.1⟩
        have h0 : P.1.beta (⟨0, P.2.1⟩ : Fin P.1.len).castSucc = σ := P.2.2.1
        rw [h0] at hfac
        rwa [P.1.toCoVTrajectory_term P.2.1],
      by
        split_ifs with hq
        · have hne0 := P.1.ne_step ⟨0, P.2.1⟩
          have h0 : P.1.beta (⟨0, P.2.1⟩ : Fin P.1.len).castSucc = σ := P.2.2.1
          have h1 : P.1.beta (⟨0, P.2.1⟩ : Fin P.1.len).succ =
              (P.1.toCoVTrajectory P.2.1).tau
                ⟨(P.1.toCoVTrajectory P.2.1).len - 1, Nat.sub_lt hq zero_lt_one⟩ := by
            dsimp [VTrajectory.toCoVTrajectory]
            have hq' : (P.1.toCoVTrajectory P.2.1).len = P.1.len - 1 := rfl
            exact congrArg P.1.beta (Fin.ext (by dsimp; omega))
          rw [h0, h1] at hne0; exact hne0
        · have hlen1 : P.1.len = 1 := by
            have hq' : ¬ 0 < (P.1.toCoVTrajectory P.2.1).len := hq
            have hlenQ : (P.1.toCoVTrajectory P.2.1).len = P.1.len - 1 := rfl
            omega
          have hne0 := P.1.ne_step ⟨0, P.2.1⟩
          have h0 : P.1.beta (⟨0, P.2.1⟩ : Fin P.1.len).castSucc = σ := P.2.2.1
          have h1 : P.1.beta (⟨0, P.2.1⟩ : Fin P.1.len).succ = η := by
            have hlast : (⟨0, P.2.1⟩ : Fin P.1.len).succ = Fin.last P.1.len :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
            rw [hlast, ← P.1.term_def]; exact P.2.2.2
          rw [h0, h1] at hne0; exact hne0⟩
  invFun Q :=
    ⟨Q.1.toVTrajectory hσ hσc (Q.2.1.symm ▸ hpair) Q.2.2.1 Q.2.2.2,
      Nat.succ_pos _, rfl,
      Q.1.toVTrajectory_term hσ hσc (Q.2.1.symm ▸ hpair) Q.2.2.1 Q.2.2.2⟩
  left_inv P := by
    refine Subtype.ext (VTrajectory.ext (by simp [Nat.sub_add_cancel P.2.1]) fun i => ?_)
    dsimp only [CoVTrajectory.toVTrajectory, VTrajectory.toCoVTrajectory]
    have hi : (i : ℕ) ≤ P.1.len := by
      have := i.isLt
      simp only [CoVTrajectory.toVTrajectory_len, VTrajectory.toCoVTrajectory_len] at this
      omega
    by_cases h0 : (i : ℕ) = 0
    · refine (dite_eq_left h0).trans ?_
      refine P.2.2.1.symm.trans (P.1.init_def.trans (congrArg P.1.beta (Fin.ext ?_)))
      change 0 = (i : ℕ); exact h0.symm
    · refine (dite_eq_right h0).trans ?_
      have hlen : (P.1.toCoVTrajectory P.2.1).len = P.1.len - 1 := rfl
      by_cases hl : (i : ℕ) = (P.1.toCoVTrajectory P.2.1).len + 1
      · refine (dite_eq_left hl).trans ?_
        refine P.2.2.2.symm.trans (P.1.term_def.trans (congrArg P.1.beta (Fin.ext ?_)))
        simp only [Fin.val_last]; change P.1.len = (i : ℕ); omega
      · refine (dite_eq_right hl).trans (congrArg P.1.beta (Fin.ext ?_))
        change P.1.len - 1 - ((P.1.toCoVTrajectory P.2.1).len - (i : ℕ)) = (i : ℕ)
        omega
  right_inv Q := by
    refine Subtype.ext (CoVTrajectory.ext (by simp) fun i => ?_)
    dsimp only [VTrajectory.toCoVTrajectory, CoVTrajectory.toVTrajectory]
    have hi : (i : ℕ) ≤ Q.1.len := by
      have := i.isLt
      simp only [VTrajectory.toCoVTrajectory_len, CoVTrajectory.toVTrajectory_len] at this
      omega
    exact congrArg Q.1.beta (Fin.ext (by
      change Q.1.len - ((Q.1.len + 1) - 1 - (i : ℕ)) = (i : ℕ)
      omega))

/-- Reverse a positive-length `(q + 1)`-dimensional `V`-trajectory starting at `η` with `(α, η) ∈
V.pairs` by appending the pair `(α, η)` at the end, yielding a `q`-dimensional co-`V`-trajectory
ending at `α`. -/
def VTrajectory.reverseWithPair (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    V.CoVTrajectory q where
  len := P.len
  beta i := if hi : (i : ℕ) < P.len then P.alpha ⟨P.len - 1 - i, by omega⟩ else α
  tau i := P.beta ⟨P.len - 1 - i, by have := i.isLt; omega⟩
  beta_mem i := by
    split_ifs with hi
    · exact P.alpha_mem _
    · exact ⟨hα, by have := V.card_add_one_of_mem hpair; have := (P.beta_mem 0).2
                    rw [← P.init_def, hinit] at *; omega⟩
  tau_mem i := P.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    split_ifs with hlt
    · have hlt' : P.len - 2 - (i : ℕ) < P.len := by omega
      rw [show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
          (⟨P.len - 2 - (i : ℕ), hlt'⟩ : Fin P.len).succ from
          Fin.ext (by simp only [Fin.val_succ]; omega),
        show (⟨P.len - 1 - ((i : ℕ) + 1), by omega⟩ : Fin P.len) =
          ⟨P.len - 2 - (i : ℕ), hlt'⟩ from Fin.ext (by dsimp; omega)]
      exact P.paired ⟨P.len - 2 - (i : ℕ), hlt'⟩
    · rw [show P.beta ⟨P.len - 1 - (i : ℕ), by omega⟩ = η from
        (congrArg P.beta (Fin.ext (by dsimp; omega))).trans (P.init_def.symm.trans hinit)]
      exact hpair
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    rw [dite_eq_left hi]
    have hlt : P.len - 1 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 1 - (i : ℕ), hlt⟩ : Fin P.len).castSucc from
      Fin.ext (by simp only [Fin.val_castSucc])]
    exact P.facet ⟨P.len - 1 - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_left hi]
    split_ifs with h1
    · intro heq
      have hlt1 : P.len - 1 - (i : ℕ) < P.len := by omega
      have hlt2 : P.len - 2 - (i : ℕ) < P.len := by omega
      have hax : (⟨P.len - 1 - ((i : ℕ) + 1), by omega⟩ : Fin P.len) =
          ⟨P.len - 2 - (i : ℕ), hlt2⟩ := Fin.ext (by dsimp; omega)
      rw [hax] at heq
      have hp := P.paired ⟨P.len - 1 - (i : ℕ), hlt1⟩
      rw [heq] at hp
      have hb := V.pairUp_unique hp (P.paired ⟨P.len - 2 - (i : ℕ), hlt2⟩)
      rw [show (⟨P.len - 2 - (i : ℕ), hlt2⟩ : Fin P.len).succ =
          (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hb
      exact P.ne_step ⟨P.len - 1 - (i : ℕ), hlt1⟩ hb.symm
    · intro heq
      have hax : (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin P.len) = ⟨0, hlen⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hax] at heq
      have hp0 := P.paired ⟨0, hlen⟩
      rw [heq] at hp0
      have hb := V.pairUp_unique hp0 hpair
      rw [← hinit, P.init_def] at hb
      exact P.ne_step ⟨0, hlen⟩ hb.symm

@[simp] theorem VTrajectory.reverseWithPair_len (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    (P.reverseWithPair hlen hα hpair hinit).len = P.len := rfl

theorem VTrajectory.reverseWithPair_init (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    (P.reverseWithPair hlen hα hpair hinit).init =
      P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ := by
  rw [CoVTrajectory.init_def]; dsimp only [reverseWithPair]
  refine (dite_eq_left hlen).trans (congrArg P.alpha (Fin.ext ?_))
  rfl

theorem VTrajectory.reverseWithPair_term (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    (P.reverseWithPair hlen hα hpair hinit).term = α := by
  rw [CoVTrajectory.term_def]; dsimp only [reverseWithPair]
  simp [Fin.val_last]

/-- Reverse a closed nontrivial co-`V`-trajectory of dimension `q` into a closed nontrivial
`V`-trajectory of dimension `q + 1` of the same length. -/
def CoVTrajectory.closedToVTrajectory (Q : V.CoVTrajectory q) (hlen : 0 < Q.len)
    (hclosed : Q.term = Q.init) : V.VTrajectory (q + 1) where
  len := Q.len
  beta i := if hi : (i : ℕ) = 0 then Q.tau ⟨0, hlen⟩
    else Q.tau ⟨Q.len - i, by have := i.isLt; omega⟩
  alpha i := Q.beta ⟨Q.len - i, by have := i.isLt; omega⟩
  beta_mem i := by split_ifs <;> exact Q.tau_mem _
  alpha_mem i := Q.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    have hlt : Q.len - ((i : ℕ) + 1) < Q.len := by omega
    rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
        (⟨Q.len - ((i : ℕ) + 1), hlt⟩ : Fin Q.len).succ from
        Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact Q.paired ⟨Q.len - ((i : ℕ) + 1), hlt⟩
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    split_ifs with h0
    · rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) = Fin.last Q.len from
          Fin.ext (by simp only [Fin.val_last]; omega),
        ← Q.term_def, hclosed, Q.init_def]
      exact Q.facet ⟨0, hlen⟩
    · have hlt : Q.len - (i : ℕ) < Q.len := by omega
      rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
          (⟨Q.len - (i : ℕ), hlt⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
      exact Q.facet ⟨Q.len - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h1
    · intro heq
      have hlt2 : Q.len - 1 < Q.len := Nat.sub_lt hlen zero_lt_one
      rw [show (⟨Q.len - ((i : ℕ) + 1), by omega⟩ : Fin Q.len) = ⟨Q.len - 1, hlt2⟩ from
        Fin.ext (by dsimp; omega)] at heq
      have hp := Q.paired ⟨0, hlen⟩
      rw [heq] at hp
      have hbeq := V.pairUp_inj hp (Q.paired ⟨Q.len - 1, hlt2⟩)
      have hl : (⟨Q.len - 1, hlt2⟩ : Fin Q.len).succ = Fin.last Q.len :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      rw [hl, ← Q.term_def, hclosed, Q.init_def] at hbeq
      exact Q.ne_step ⟨0, hlen⟩ hbeq.symm
    · intro heq
      have hlt1 : Q.len - (i : ℕ) < Q.len := by omega
      have hlt2 : Q.len - ((i : ℕ) + 1) < Q.len := by omega
      have hp := Q.paired ⟨Q.len - (i : ℕ), hlt1⟩
      rw [heq] at hp
      have hbeq := V.pairUp_inj hp (Q.paired ⟨Q.len - ((i : ℕ) + 1), hlt2⟩)
      rw [show (⟨Q.len - ((i : ℕ) + 1), hlt2⟩ : Fin Q.len).succ =
          (⟨Q.len - (i : ℕ), hlt1⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hbeq
      exact Q.ne_step ⟨Q.len - (i : ℕ), hlt1⟩ hbeq.symm

@[simp] theorem CoVTrajectory.closedToVTrajectory_len (Q : V.CoVTrajectory q) (hlen : 0 < Q.len)
    (hclosed : Q.term = Q.init) : (Q.closedToVTrajectory hlen hclosed).len = Q.len := rfl

theorem CoVTrajectory.closedToVTrajectory_term_eq_init (Q : V.CoVTrajectory q)
    (hlen : 0 < Q.len) (hclosed : Q.term = Q.init) :
    (Q.closedToVTrajectory hlen hclosed).term = (Q.closedToVTrajectory hlen hclosed).init := by
  change (if hi : ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ) = 0 then Q.tau ⟨0, hlen⟩
      else Q.tau ⟨Q.len - ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ),
        by have := (Fin.last Q.len).isLt; omega⟩) =
    (if hi : ((0 : Fin (Q.len + 1)) : ℕ) = 0 then Q.tau ⟨0, hlen⟩
      else Q.tau ⟨Q.len - ((0 : Fin (Q.len + 1)) : ℕ), by omega⟩)
  rw [dite_eq_right (by simp only [Fin.val_last]; omega), dite_eq_left (Fin.val_zero _)]
  exact congrArg Q.tau (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Reverse a closed nontrivial `V`-trajectory of dimension `q + 1` into a closed nontrivial
co-`V`-trajectory of dimension `q` of the same length. -/
def VTrajectory.closedToCoVTrajectory (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    (hclosed : P.term = P.init) : V.CoVTrajectory q where
  len := P.len
  beta i := if hi : (i : ℕ) = 0 then P.alpha ⟨0, hlen⟩
    else P.alpha ⟨P.len - i, by have := i.isLt; omega⟩
  tau i := P.beta ⟨P.len - i, by have := i.isLt; omega⟩
  beta_mem i := by split_ifs <;> exact P.alpha_mem _
  tau_mem i := P.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    have hlt : P.len - 1 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - ((i : ℕ) + 1), by omega⟩ : Fin P.len) = ⟨P.len - 1 - (i : ℕ), hlt⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨P.len - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 1 - (i : ℕ), hlt⟩ : Fin P.len).succ from
        Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact P.paired ⟨P.len - 1 - (i : ℕ), hlt⟩
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    split_ifs with h0
    · rw [show (⟨P.len - (i : ℕ), by omega⟩ : Fin (P.len + 1)) = Fin.last P.len from
          Fin.ext (by simp only [Fin.val_last]; omega),
        ← P.term_def, hclosed, P.init_def]
      exact P.facet ⟨0, hlen⟩
    · have hlt : P.len - (i : ℕ) < P.len := by omega
      rw [show (⟨P.len - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
          (⟨P.len - (i : ℕ), hlt⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
      exact P.facet ⟨P.len - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h1
    · intro heq
      have hlt2 : P.len - 1 < P.len := Nat.sub_lt hlen zero_lt_one
      rw [show (⟨P.len - ((i : ℕ) + 1), by omega⟩ : Fin P.len) = ⟨P.len - 1, hlt2⟩ from
        Fin.ext (by dsimp; omega)] at heq
      have hp := P.paired ⟨0, hlen⟩
      rw [heq] at hp
      have hbeq := V.pairUp_unique hp (P.paired ⟨P.len - 1, hlt2⟩)
      have hterm' : P.beta (⟨P.len - 1, hlt2⟩ : Fin P.len).succ = P.init := by
        have hl : (⟨P.len - 1, hlt2⟩ : Fin P.len).succ = Fin.last P.len :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        rw [hl, ← P.term_def]; exact hclosed
      exact P.ne_step ⟨0, hlen⟩ (P.init_def.symm.trans (hterm'.symm.trans hbeq.symm))
    · intro heq
      have hlt1 : P.len - (i : ℕ) < P.len := by omega
      have hlt2 : P.len - ((i : ℕ) + 1) < P.len := by omega
      have hp := P.paired ⟨P.len - (i : ℕ), hlt1⟩
      rw [heq] at hp
      have hbeq := V.pairUp_unique hp (P.paired ⟨P.len - ((i : ℕ) + 1), hlt2⟩)
      rw [show (⟨P.len - ((i : ℕ) + 1), hlt2⟩ : Fin P.len).succ =
          (⟨P.len - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hbeq
      exact P.ne_step ⟨P.len - (i : ℕ), hlt1⟩ hbeq.symm

/-- A gradient discrete vector field admits no nontrivial closed co-`V`-trajectories. -/
theorem IsGradient.no_closed_coVTrajectory (hV : V.IsGradient) {q : ℕ}
    (Q : V.CoVTrajectory q) (hlen : 0 < Q.len) : Q.term ≠ Q.init := fun hclosed =>
  hV (Q.closedToVTrajectory hlen hclosed)
    (by rw [CoVTrajectory.closedToVTrajectory_len]; exact hlen)
    (Q.closedToVTrajectory_term_eq_init hlen hclosed)

/-- Along any co-`V`-trajectory of a gradient field, the sequence `Q.beta` is injective. -/
theorem IsGradient.co_beta_injective (hV : V.IsGradient) {q : ℕ} (Q : V.CoVTrajectory q) :
    Function.Injective Q.beta := by
  have aux : ∀ i j : Fin (Q.len + 1), (i : ℕ) ≤ (j : ℕ) → Q.beta i = Q.beta j → i = j := by
    intro i j hle hij
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Fin.ext heq
    · exfalso
      let Qsub : V.CoVTrajectory q :=
        { len := (j : ℕ) - (i : ℕ)
          beta := fun k => Q.beta ⟨(i : ℕ) + k, by have := k.isLt; have := j.isLt; omega⟩
          tau := fun k => Q.tau ⟨(i : ℕ) + k, by have := k.isLt; omega⟩
          beta_mem := fun _ => Q.beta_mem _
          tau_mem := fun _ => Q.tau_mem _
          paired := fun k => by
            have := k.isLt
            have hlt' : (i : ℕ) + (k : ℕ) < Q.len := by omega
            rw [show (⟨(i : ℕ) + (k.succ : ℕ), by have := k.succ.isLt; omega⟩ : Fin (Q.len + 1)) =
                (⟨(i : ℕ) + (k : ℕ), hlt'⟩ : Fin Q.len).succ from
              Fin.ext (by simp only [Fin.val_succ]; omega)]
            exact Q.paired ⟨(i : ℕ) + (k : ℕ), hlt'⟩
          facet := fun k => Q.facet ⟨(i : ℕ) + k, by have := k.isLt; omega⟩
          ne_step := fun k => by
            have := k.isLt
            have hlt' : (i : ℕ) + (k : ℕ) < Q.len := by omega
            rw [show (⟨(i : ℕ) + (k.castSucc : ℕ), by have := k.castSucc.isLt; omega⟩ :
                  Fin (Q.len + 1)) = (⟨(i : ℕ) + (k : ℕ), hlt'⟩ : Fin Q.len).castSucc from
                Fin.ext (by simp only [Fin.val_castSucc]),
              show (⟨(i : ℕ) + (k.succ : ℕ), by have := k.succ.isLt; omega⟩ :
                  Fin (Q.len + 1)) = (⟨(i : ℕ) + (k : ℕ), hlt'⟩ : Fin Q.len).succ from
                Fin.ext (by simp only [Fin.val_succ]; omega)]
            exact Q.ne_step ⟨(i : ℕ) + (k : ℕ), hlt'⟩ }
      have hclosed : Qsub.term = Qsub.init := by
        rw [CoVTrajectory.term_def, CoVTrajectory.init_def]; dsimp only [Qsub]
        exact (congrArg Q.beta (Fin.ext (by simp only [Fin.val_last]; omega))).trans hij.symm
      exact hV.no_closed_coVTrajectory Qsub (Nat.sub_pos_of_lt hlt) hclosed
  intro i j hij
  rcases Nat.le_total (i : ℕ) (j : ℕ) with hle | hle
  · exact aux i j hle hij
  · exact (aux j i hle hij.symm).symm

/-- When `V` is gradient and `K` has finitely many faces, there are only finitely many
`V`-trajectories of any fixed dimension `q`. -/
theorem IsGradient.finite_vTrajectory (hV : V.IsGradient) (hfin : K.faces.Finite) (q : ℕ) :
    Finite (V.VTrajectory q) := by
  classical
  let S : Finset (Finset ι) := hfin.toFinset
  refine Finite.of_injective (fun P : V.VTrajectory q =>
      (⟨⟨P.len, by
          have hle := Fintype.card_le_of_injective
            (fun i : Fin (P.len + 1) =>
              (⟨P.beta i, hfin.mem_toFinset.mpr (P.beta_mem i).1⟩ : S))
            (fun i j hij => hV.beta_injective P (congrArg Subtype.val hij))
          simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega⟩,
        fun i : Fin (P.len + 1) =>
          (⟨P.beta i, hfin.mem_toFinset.mpr (P.beta_mem i).1⟩ : S)⟩ :
        Σ n : Fin (S.card + 1), Fin (n + 1) → S)) ?_
  intro P₁ P₂ heq
  have hlen : P₁.len = P₂.len := congrArg (fun x => (x.1 : ℕ)) heq
  apply VTrajectory.ext hlen
  intro i
  cases P₁ with | mk l₁ b₁ a₁ _ _ _ _ _ =>
  cases P₂ with | mk l₂ b₂ a₂ _ _ _ _ _ =>
  dsimp at hlen heq; subst hlen
  exact congrArg Subtype.val (congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) i)

/-- When `V` is gradient and `K` has finitely many faces, there are only finitely many
co-`V`-trajectories of any fixed dimension `q`. -/
theorem IsGradient.finite_coVTrajectory (hV : V.IsGradient) (hfin : K.faces.Finite) (q : ℕ) :
    Finite (V.CoVTrajectory q) := by
  classical
  let S : Finset (Finset ι) := hfin.toFinset
  refine Finite.of_injective (fun Q : V.CoVTrajectory q =>
      (⟨⟨Q.len, by
          have hle := Fintype.card_le_of_injective
            (fun i : Fin (Q.len + 1) =>
              (⟨Q.beta i, hfin.mem_toFinset.mpr (Q.beta_mem i).1⟩ : S))
            (fun i j hij => hV.co_beta_injective Q (congrArg Subtype.val hij))
          simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega⟩,
        fun i : Fin (Q.len + 1) =>
          (⟨Q.beta i, hfin.mem_toFinset.mpr (Q.beta_mem i).1⟩ : S)⟩ :
        Σ n : Fin (S.card + 1), Fin (n + 1) → S)) ?_
  intro Q₁ Q₂ heq
  have hlen : Q₁.len = Q₂.len := congrArg (fun x => (x.1 : ℕ)) heq
  apply CoVTrajectory.ext hlen
  intro i
  cases Q₁ with | mk l₁ b₁ t₁ _ _ _ _ _ =>
  cases Q₂ with | mk l₂ b₂ t₂ _ _ _ _ _ =>
  dsimp at hlen heq; subst hlen
  exact congrArg Subtype.val (congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) i)

end Reversal

end PreAbstractSimplicialComplex.FormanVectorField

/-! ### Signed incidences, trajectory weights, and critical chains -/

namespace AbstractSimplicialComplex

section Incidence

variable {ι : Type*} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)

/-- The signed incidence coefficient `[σ : τ]` between faces of `K` with respect to the vertex
order: `boundaryCell R cσ cτ` when `σ, τ ∈ K`, `τ ⊂ σ`, and `σ.card = τ.card + 1`, and `0`
otherwise. -/
def incidence (R : Type*) [Ring R] (σ τ : Finset ι) : R := by
  classical
  exact if h : σ ∈ K ∧ τ ∈ K ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 then
    let q := τ.card - 1
    have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces h.2.1).1
    have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
    have hτc : τ.card = q + 1 := by dsimp only [q]; omega
    TauCeti.OrderedSimplicialChain.boundaryCell R (⟨⟨σ, h.1⟩, hσc⟩ : K.RealizationCell (q + 1))
      (⟨⟨τ, h.2.1⟩, hτc⟩ : K.RealizationCell q)
  else 0

variable {K}

private theorem boundaryCell_congr (R : Type*) [Ring R] {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (cσ₁ : K.RealizationCell (q₁ + 1)) (cτ₁ : K.RealizationCell q₁)
    (cσ₂ : K.RealizationCell (q₂ + 1)) (cτ₂ : K.RealizationCell q₂)
    (hσ : cσ₁.1.1 = cσ₂.1.1) (hτ : cτ₁.1.1 = cτ₂.1.1) :
    TauCeti.OrderedSimplicialChain.boundaryCell R cσ₁ cτ₁ =
      TauCeti.OrderedSimplicialChain.boundaryCell R cσ₂ cτ₂ := by
  subst hq
  have h1 : cσ₁ = cσ₂ := Subtype.ext (Subtype.ext hσ)
  have h2 : cτ₁ = cτ₂ := Subtype.ext (Subtype.ext hτ)
  rw [h1, h2]

/-- On a pair of cells of dimensions `q + 1` and `q`, `incidence` coincides with the coefficient
of `TauCeti.OrderedSimplicialChain.boundaryCell`. -/
theorem incidence_eq_boundaryCell (R : Type*) [Ring R] {q : ℕ}
    (cσ : K.RealizationCell (q + 1)) (cτ : K.RealizationCell q) :
    K.incidence R cσ.1.1 cτ.1.1 =
      TauCeti.OrderedSimplicialChain.boundaryCell R cσ cτ := by
  classical
  unfold incidence
  split_ifs with h
  · exact boundaryCell_congr R (by have := cτ.2; omega) _ _ cσ cτ rfl rfl
  · refine (TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R cσ cτ
      fun hsub => h ⟨cσ.1.2, cτ.1.2, ?_, ?_⟩).symm
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        have hc := congrArg Finset.card heq; rw [cτ.2, cσ.2] at hc; omega⟩
    · rw [cσ.2, cτ.2]

/-- If `τ` is not a proper subset of `σ`, the incidence coefficient vanishes. -/
theorem incidence_eq_zero_of_not_ssubset (R : Type*) [Ring R] {σ τ : Finset ι}
    (h : ¬ τ ⊂ σ) : K.incidence R σ τ = 0 := by
  classical
  unfold incidence; exact dite_eq_right fun h' => h h'.2.2.1

/-- The incidence coefficient `[σ : τ]` is nonzero over a nontrivial ring iff `τ` is a
codimension-one face of `σ` in `K`. -/
theorem incidence_ne_zero_iff (R : Type*) [Ring R] [Nontrivial R] {σ τ : Finset ι} :
    K.incidence R σ τ ≠ 0 ↔ σ ∈ K ∧ τ ∈ K ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 := by
  classical
  constructor
  · intro hne; by_contra hnot; exact hne (by unfold incidence; exact dite_eq_right hnot)
  · intro h
    have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces h.2.1).1
    let q := τ.card - 1
    have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
    have hτc : τ.card = q + 1 := by dsimp only [q]; omega
    let cσ : K.RealizationCell (q + 1) := ⟨⟨σ, h.1⟩, hσc⟩
    let cτ : K.RealizationCell q := ⟨⟨τ, h.2.1⟩, hτc⟩
    rw [show K.incidence R σ τ = K.incidence R cσ.1.1 cτ.1.1 from rfl,
      incidence_eq_boundaryCell, TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff]
    exact h.2.2.1.subset

/-- For a codimension-one pair `τ ⊂ σ` in `K`, the square of `[σ : τ]` is `1`. -/
theorem incidence_sq_eq_one (R : Type*) [Ring R] {σ τ : Finset ι}
    (hσ : σ ∈ K) (hτ : τ ∈ K) (hsub : τ ⊂ σ) (hcard : σ.card = τ.card + 1) :
    K.incidence R σ τ * K.incidence R σ τ = 1 := by
  have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hτ).1
  let q := τ.card - 1
  have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
  have hτc : τ.card = q + 1 := by dsimp only [q]; omega
  let cσ : K.RealizationCell (q + 1) := ⟨⟨σ, hσ⟩, hσc⟩
  let cτ : K.RealizationCell q := ⟨⟨τ, hτ⟩, hτc⟩
  rw [show K.incidence R σ τ = K.incidence R cσ.1.1 cτ.1.1 from rfl, incidence_eq_boundaryCell]
  obtain ⟨j, hj⟩ := (cσ.exists_face_eq_iff_subset cτ).mpr hsub.subset
  rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow]

/-- The incidence coefficient over `R` is the integer cast of the incidence coefficient over `ℤ`. -/
theorem incidence_int_cast (R : Type*) [Ring R] (σ τ : Finset ι) :
    (K.incidence ℤ σ τ : R) = K.incidence R σ τ := by
  classical
  unfold incidence
  split_ifs with h
  · have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces h.2.1).1
    let q := τ.card - 1
    have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
    have hτc : τ.card = q + 1 := by dsimp only [q]; omega
    let cσ : K.RealizationCell (q + 1) := ⟨⟨σ, h.1⟩, hσc⟩
    let cτ : K.RealizationCell q := ⟨⟨τ, h.2.1⟩, hτc⟩
    by_cases hsub : cτ.1.1 ⊆ cσ.1.1
    · obtain ⟨j, hj⟩ := (cσ.exists_face_eq_iff_subset cτ).mpr hsub
      dsimp only [cσ, cτ, q] at hj ⊢
      rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
    · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ _ _ hsub,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ _ _ hsub,
        Int.cast_zero]
  · simp

end Incidence

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.FormanVectorField

section WeightsAndCriticalChains

open _root_.AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {V : K.toPreAbstractSimplicialComplex.FormanVectorField}

/-- The terminal `q`-cell of a `V`-trajectory. -/
def VTrajectory.termCell {q : ℕ} (P : V.VTrajectory q) : K.RealizationCell q :=
  ⟨⟨P.term, (P.beta_mem _).1⟩, (P.beta_mem _).2⟩

/-- The terminal `q`-cell of a co-`V`-trajectory. -/
def CoVTrajectory.termCell {q : ℕ} (Q : V.CoVTrajectory q) : K.RealizationCell q :=
  ⟨⟨Q.term, (Q.beta_mem _).1⟩, (Q.beta_mem _).2⟩

/-- The integer-valued signed weight `∏ i, (-[β_i : α_i] * [β_{i+1} : α_i])` of a
`V`-trajectory. -/
def VTrajectory.weightInt {q : ℕ} (P : V.VTrajectory q) : ℤ :=
  ∏ i : Fin P.len,
    (- K.incidence ℤ (P.beta i.castSucc) (P.alpha i) *
      K.incidence ℤ (P.beta i.succ) (P.alpha i))

/-- The signed weight of a `V`-trajectory in any ring `R`, cast from `ℤ`. -/
def VTrajectory.weight {q : ℕ} (P : V.VTrajectory q) (R : Type*) [Ring R] : R := (P.weightInt : R)

/-- The integer-valued signed weight `∏ i, (-[τ_i : β_i] * [τ_i : β_{i+1}])` of a
co-`V`-trajectory. -/
def CoVTrajectory.weightInt {q : ℕ} (Q : V.CoVTrajectory q) : ℤ :=
  ∏ i : Fin Q.len,
    (- K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) *
      K.incidence ℤ (Q.tau i) (Q.beta i.succ))

/-- The signed weight of a co-`V`-trajectory in any ring `R`, cast from `ℤ`. -/
def CoVTrajectory.weight {q : ℕ} (Q : V.CoVTrajectory q) (R : Type*) [Ring R] : R :=
  (Q.weightInt : R)

@[simp] theorem VTrajectory.weight_refl {q : ℕ} {P : V.VTrajectory q} (hlen : P.len = 0)
    (R : Type*) [Ring R] : P.weight R = 1 := by
  simp only [weight, weightInt]
  have hprod : (∏ i : Fin P.len,
      (- K.incidence ℤ (P.beta i.castSucc) (P.alpha i) *
        K.incidence ℤ (P.beta i.succ) (P.alpha i))) = 1 := by
    apply Finset.prod_eq_one; intro i; exfalso; have := i.isLt; omega
  rw [hprod, Int.cast_one]

@[simp] theorem CoVTrajectory.weight_refl {q : ℕ} {Q : V.CoVTrajectory q} (hlen : Q.len = 0)
    (R : Type*) [Ring R] : Q.weight R = 1 := by
  simp only [weight, weightInt]
  have hprod : (∏ i : Fin Q.len,
      (- K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) *
        K.incidence ℤ (Q.tau i) (Q.beta i.succ))) = 1 := by
    apply Finset.prod_eq_one; intro i; exfalso; have := i.isLt; omega
  rw [hprod, Int.cast_one]

/-- Concatenation multiplies trajectory weights. -/
theorem VTrajectory.weight_trans {q : ℕ} (P₁ P₂ : V.VTrajectory q) (h : P₁.term = P₂.init)
    (R : Type*) [Ring R] : (P₁.trans P₂ h).weight R = P₁.weight R * P₂.weight R := by
  classical
  simp only [weight, ← Int.cast_mul]; congr 1; unfold weightInt
  let e : Fin (P₁.len + P₂.len) ≃ Fin P₁.len ⊕ Fin P₂.len := finSumFinEquiv.symm
  let f1 : Fin P₁.len → ℤ := fun j =>
    - K.incidence ℤ (P₁.beta j.castSucc) (P₁.alpha j) *
      K.incidence ℤ (P₁.beta j.succ) (P₁.alpha j)
  let f2 : Fin P₂.len → ℤ := fun j =>
    - K.incidence ℤ (P₂.beta j.castSucc) (P₂.alpha j) *
      K.incidence ℤ (P₂.beta j.succ) (P₂.alpha j)
  have hprod : (∏ i : Fin (P₁.len + P₂.len),
      (- K.incidence ℤ ((P₁.trans P₂ h).beta i.castSucc) ((P₁.trans P₂ h).alpha i) *
        K.incidence ℤ ((P₁.trans P₂ h).beta i.succ) ((P₁.trans P₂ h).alpha i))) =
      ∏ s : Fin P₁.len ⊕ Fin P₂.len, Sum.elim f1 f2 s := by
    refine Fintype.prod_equiv e _ _ fun i => ?_
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt
      have he : e (Fin.castAdd P₂.len j) = Sum.inl j := by
        dsimp [e]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [he]
      simp only [Sum.elim_inl, f1, trans, Fin.addCases_left, Fin.val_castSucc, Fin.val_castAdd,
        Fin.val_succ]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      have hb0 : (⟨(j : ℕ), by omega⟩ : Fin (P₁.len + 1)) = j.castSucc :=
        Fin.ext (by simp [Fin.val_castSucc])
      have hb1 : (⟨(j : ℕ) + 1, by omega⟩ : Fin (P₁.len + 1)) = j.succ :=
        Fin.ext (by simp [Fin.val_succ])
      rw [hb0, hb1]
    | right j =>
      have := j.isLt
      have he : e (Fin.natAdd P₁.len j) = Sum.inr j := by
        dsimp [e]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [he]
      simp only [Sum.elim_inr, f2, trans, Fin.addCases_right, Fin.val_castSucc, Fin.val_natAdd,
        Fin.val_succ]
      split_ifs with h1 h2
      · omega
      · have hj0 : (j : ℕ) = 0 := by omega
        rw [show P₁.beta ⟨P₁.len + (j : ℕ), Nat.lt_succ_of_le h1⟩ = P₁.term from
            congrArg P₁.beta (Fin.ext (by simp [hj0])), h,
          show P₂.init = P₂.beta j.castSucc from congrArg P₂.beta (Fin.ext (by simp [hj0])),
          show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
      · omega
      · rw [show (⟨P₁.len + (j : ℕ) - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.castSucc from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
  exact hprod.trans (Fintype.prod_sum_type (Sum.elim f1 f2))

private theorem prod_neg_mul_int {n : ℕ} (f g : Fin n → ℤ) :
    (∏ i : Fin n, (- f i * g i)) = (-1 : ℤ) ^ n * (∏ i, f i) * (∏ i, g i) := by
  simp_rw [show ∀ i, - f i * g i = (-1 : ℤ) * f i * g i by intro i; ring]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem prod_fin_split_head {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) :
    (∏ i : Fin n, f i) = f ⟨0, hn⟩ * ∏ j : Fin (n - 1), f ⟨j + 1, by omega⟩ := by
  have hne : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  let f' : Fin ((n - 1) + 1) → ℤ := fun i => f (i.cast hne.symm)
  have h1 : (∏ i : Fin n, f i) = ∏ i : Fin ((n - 1) + 1), f' i :=
    Fintype.prod_equiv (finCongr hne) f f' fun _ => rfl
  rw [h1, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (congrArg f (Fin.ext rfl)) ?_
  refine Finset.prod_congr rfl fun j _ => congrArg f (Fin.ext (by simp [Fin.val_succ]))

private theorem prod_fin_split_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) :
    (∏ i : Fin n, f i) =
      (∏ j : Fin (n - 1), f ⟨j, by omega⟩) * f ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  have hne : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  let f' : Fin ((n - 1) + 1) → ℤ := fun i => f (i.cast hne.symm)
  have h1 : (∏ i : Fin n, f i) = ∏ i : Fin ((n - 1) + 1), f' i :=
    Fintype.prod_equiv (finCongr hne) f f' fun _ => rfl
  rw [h1, Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) ?_ (congrArg f (Fin.ext (by simp)))
  refine Finset.prod_congr rfl fun j _ => congrArg f (Fin.ext (by simp))

/-- Reversing the interior of a `V`-trajectory relates its weight to the resulting co-`V`-trajectory
weight via the two endpoint incidences. -/
theorem VTrajectory.toCoVTrajectory_weight {q : ℕ} (P : V.VTrajectory (q + 1))
    (hlen : 0 < P.len) (R : Type*) [Ring R] :
    P.weight R =
      (- K.incidence R P.init (P.toCoVTrajectory hlen).term *
        K.incidence R P.term (P.toCoVTrajectory hlen).init) *
      (P.toCoVTrajectory hlen).weight R := by
  simp only [VTrajectory.weight, CoVTrajectory.weight, ← K.incidence_int_cast R,
    ← Int.cast_neg, ← Int.cast_mul]
  congr 1; unfold VTrajectory.weightInt CoVTrajectory.weightInt
  rw [prod_neg_mul_int, prod_neg_mul_int]
  have hlen_eq : P.len = (P.len - 1) + 1 := (Nat.sub_add_cancel hlen).symm
  let f : Fin P.len → ℤ := fun i => K.incidence ℤ (P.beta i.castSucc) (P.alpha i)
  let g : Fin P.len → ℤ := fun i => K.incidence ℤ (P.beta i.succ) (P.alpha i)
  have hf_split := prod_fin_split_head hlen f
  have hg_split := prod_fin_split_last hlen g
  let Q := P.toCoVTrajectory hlen
  have hlenQ : Q.len = P.len - 1 := rfl
  let rev : Fin Q.len ≃ Fin (P.len - 1) :=
    ⟨fun k => ⟨P.len - 2 - k, by have hk : (k : ℕ) < P.len - 1 := k.isLt; omega⟩,
     fun k => ⟨P.len - 2 - k, by have hk := k.isLt; change P.len - 2 - (k : ℕ) < P.len - 1; omega⟩,
     fun k => Fin.ext (by have hk : (k : ℕ) < P.len - 1 := k.isLt; dsimp only; omega),
     fun k => Fin.ext (by have hk := k.isLt; dsimp only; omega)⟩
  have hf'_eq : (∏ i : Fin Q.len, K.incidence ℤ (Q.tau i) (Q.beta i.castSucc)) =
      ∏ j : Fin (P.len - 1), f ⟨j + 1, by omega⟩ := by
    refine Fintype.prod_equiv rev _ (fun j : Fin (P.len - 1) => f ⟨j + 1, by omega⟩) fun k => ?_
    have hk : (k : ℕ) < P.len - 1 := k.isLt
    dsimp [f, rev, Q, toCoVTrajectory]
    exact congrArg₂ (K.incidence ℤ)
      (congrArg P.beta (Fin.ext (by
        change P.len - 1 - (k : ℕ) = (P.len - 2 - (k : ℕ)) + 1 + 0; omega)))
      (congrArg P.alpha (Fin.ext (by
        change P.len - 1 - (k : ℕ) = (P.len - 2 - (k : ℕ)) + 1; omega)))
  have hg'_eq : (∏ i : Fin Q.len, K.incidence ℤ (Q.tau i) (Q.beta i.succ)) =
      ∏ j : Fin (P.len - 1), g ⟨j, by omega⟩ := by
    refine Fintype.prod_equiv rev _ (fun j : Fin (P.len - 1) => g ⟨j, by omega⟩) fun k => ?_
    have hk : (k : ℕ) < P.len - 1 := k.isLt
    dsimp [g, rev, Q, toCoVTrajectory]
    exact congrArg₂ (K.incidence ℤ)
      (congrArg P.beta (Fin.ext (by
        change P.len - 1 - (k : ℕ) = (P.len - 2 - (k : ℕ)) + 1; omega)))
      (congrArg P.alpha (Fin.ext (by
        change P.len - 1 - ((k : ℕ) + 1) = P.len - 2 - (k : ℕ); omega)))
  have h1 : f ⟨0, hlen⟩ = K.incidence ℤ P.init Q.term := by
    dsimp [f, Q]
    exact congrArg₂ (K.incidence ℤ)
      ((congrArg P.beta (Fin.ext rfl)).trans P.init_def.symm) (P.toCoVTrajectory_term hlen).symm
  have h2 : g ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ = K.incidence ℤ P.term Q.init := by
    dsimp [g, Q]
    exact congrArg₂ (K.incidence ℤ)
      ((congrArg P.beta (Fin.ext (by change (P.len - 1) + 1 = P.len; omega))).trans P.term_def.symm)
      (P.toCoVTrajectory_init hlen).symm
  have hpow : (-1 : ℤ) ^ P.len = -1 * (-1 : ℤ) ^ Q.len := by
    rw [hlenQ]; conv_lhs => rw [hlen_eq, pow_succ]
    ring
  change (-1 : ℤ) ^ P.len * (∏ i, f i) * (∏ i, g i) =
    (- K.incidence ℤ P.init Q.term * K.incidence ℤ P.term Q.init) *
      ((-1 : ℤ) ^ Q.len *
        (∏ i : Fin Q.len, K.incidence ℤ (Q.tau i) (Q.beta i.castSucc)) *
        (∏ i : Fin Q.len, K.incidence ℤ (Q.tau i) (Q.beta i.succ)))
  rw [hf_split, hg_split, hf'_eq, hg'_eq, h1, h2, hpow]
  ring

/-- Appending `(α₁, η₁)` when reversing a `V`-trajectory relates weights cleanly. -/
theorem VTrajectory.reverseWithPair_weight {q : ℕ} (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η)
    (R : Type*) [Ring R] :
    (P.reverseWithPair hlen hα hpair hinit).weight R =
      K.incidence R η α * K.incidence R P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) *
        P.weight R := by
  simp only [VTrajectory.weight, CoVTrajectory.weight, ← K.incidence_int_cast R,
    ← Int.cast_mul]
  congr 1; unfold VTrajectory.weightInt CoVTrajectory.weightInt
  rw [prod_neg_mul_int, prod_neg_mul_int]
  let Q := P.reverseWithPair hlen hα hpair hinit
  have hlenQ : Q.len = P.len := rfl
  let f : Fin P.len → ℤ := fun i => K.incidence ℤ (P.beta i.castSucc) (P.alpha i)
  let g : Fin P.len → ℤ := fun i => K.incidence ℤ (P.beta i.succ) (P.alpha i)
  let f' : Fin Q.len → ℤ := fun i => K.incidence ℤ (Q.tau i) (Q.beta i.castSucc)
  let g' : Fin Q.len → ℤ := fun i => K.incidence ℤ (Q.tau i) (Q.beta i.succ)
  let rev : Fin Q.len ≃ Fin P.len :=
    ⟨fun k => ⟨P.len - 1 - k, by have hk : (k : ℕ) < P.len := k.isLt; omega⟩,
     fun k => ⟨P.len - 1 - k, by have hk := k.isLt; change P.len - 1 - (k : ℕ) < P.len; omega⟩,
     fun k => Fin.ext (by have hk : (k : ℕ) < P.len := k.isLt; dsimp only; omega),
     fun k => Fin.ext (by have hk := k.isLt; dsimp only; omega)⟩
  have hf'_eq : (∏ i : Fin Q.len, f' i) = ∏ j : Fin P.len, f j := by
    refine Fintype.prod_equiv rev f' f fun k => ?_
    have hk : (k : ℕ) < P.len := k.isLt; dsimp [f', f, rev, Q, reverseWithPair]
    rw [dite_eq_left (by omega)]
    exact congrArg₂ (K.incidence ℤ)
      (congrArg P.beta (Fin.ext (by change P.len - 1 - (k : ℕ) = P.len - 1 - (k : ℕ) + 0; omega)))
      (congrArg P.alpha (Fin.ext rfl))
  have hg'_split : (∏ i : Fin Q.len, g' i) =
      (∏ j : Fin (P.len - 1), g' ⟨j, by rw [hlenQ]; omega⟩) *
        g' ⟨P.len - 1, by rw [hlenQ]; exact Nat.sub_lt hlen zero_lt_one⟩ := by
    have h1 : (∏ i : Fin Q.len, g' i) = ∏ j : Fin P.len, g' (j.cast hlenQ.symm) :=
      Fintype.prod_equiv (finCongr hlenQ) g' (fun j => g' (j.cast hlenQ.symm)) fun _ => rfl
    rw [h1, prod_fin_split_last hlen]
    rfl
  let rev' : Fin (P.len - 1) ≃ Fin (P.len - 1) :=
    ⟨fun k => ⟨P.len - 2 - k, by omega⟩, fun k => ⟨P.len - 2 - k, by omega⟩,
      fun k => Fin.ext (by have := k.isLt; dsimp only; omega),
      fun k => Fin.ext (by have := k.isLt; dsimp only; omega)⟩
  have hg'_tail : (∏ j : Fin (P.len - 1), g' ⟨j, by rw [hlenQ]; omega⟩) =
      ∏ j : Fin (P.len - 1), g ⟨j, by omega⟩ := by
    refine Fintype.prod_equiv rev' _ (fun j : Fin (P.len - 1) => g ⟨j, by omega⟩) fun k => ?_
    have hk := k.isLt; dsimp [g', g, rev', Q, reverseWithPair]
    rw [dite_eq_left (by omega)]
    exact congrArg₂ (K.incidence ℤ)
      (congrArg P.beta (Fin.ext (by
        change P.len - 1 - (k : ℕ) = (P.len - 2 - (k : ℕ)) + 1; omega)))
      (congrArg P.alpha (Fin.ext (by
        change P.len - 1 - ((k : ℕ) + 1) = P.len - 2 - (k : ℕ); omega)))
  have hg_split := prod_fin_split_last hlen g
  have hg'last : g' ⟨P.len - 1, by rw [hlenQ]; exact Nat.sub_lt hlen zero_lt_one⟩ =
      K.incidence ℤ η α := by
    dsimp [g', Q, reverseWithPair]
    rw [dite_eq_right (by change (P.len - 1) + 1 < P.len → False; omega),
      show P.beta ⟨P.len - 1 - (P.len - 1), by omega⟩ = η from
        (congrArg P.beta (Fin.ext (by change P.len - 1 - (P.len - 1) = 0; omega))).trans
          (P.init_def.symm.trans hinit)]
  have hglast : g ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ =
      K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) := by
    dsimp [g]
    exact congrArg (fun x => K.incidence ℤ x _)
      ((congrArg P.beta (Fin.ext (by change (P.len - 1) + 1 = P.len; omega))).trans
        P.term_def.symm)
  have hsq : K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) *
      K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) = 1 := by
    apply K.incidence_sq_eq_one ℤ (P.beta_mem _).1 (P.alpha_mem _).1
    · have hsucc : (Fin.last P.len : Fin (P.len + 1)) =
          (⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ : Fin P.len).succ :=
        Fin.ext (by change P.len = (P.len - 1) + 1; omega)
      rw [hsucc]
      exact V.ssubset_of_mem (P.paired ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩)
    · rw [(P.beta_mem _).2, (P.alpha_mem _).2]
  have hpow : (-1 : ℤ) ^ Q.len = (-1 : ℤ) ^ P.len := by rw [hlenQ]
  change (-1 : ℤ) ^ Q.len * (∏ i : Fin Q.len, f' i) * (∏ i : Fin Q.len, g' i) =
    K.incidence ℤ η α * K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) *
      ((-1 : ℤ) ^ P.len * (∏ i, f i) * (∏ i, g i))
  rw [hpow, hf'_eq, hg'_split, hg'_tail, hg_split, hg'last, hglast]
  set p := (-1 : ℤ) ^ P.len * (∏ i, f i) * (∏ j : Fin (P.len - 1), g ⟨j, by omega⟩)
  calc ((-1 : ℤ) ^ P.len * (∏ i, f i)) *
          ((∏ j : Fin (P.len - 1), g ⟨j, by omega⟩) * K.incidence ℤ η α)
      = p * K.incidence ℤ η α := by dsimp only [p]; ring
    _ = K.incidence ℤ η α * 1 * p := by ring
    _ = K.incidence ℤ η α *
          (K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) *
            K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩)) * p := by
        rw [hsq]
    _ = K.incidence ℤ η α * K.incidence ℤ P.term
          (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) *
          ((-1 : ℤ) ^ P.len * (∏ i, f i) *
            ((∏ j : Fin (P.len - 1), g ⟨j, by omega⟩) *
              K.incidence ℤ P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩))) := by
        dsimp only [p]; ring

/-- Reversing a closed nontrivial co-`V`-trajectory preserves weight on the nose. -/
theorem CoVTrajectory.closedToVTrajectory_weight {q : ℕ} (Q : V.CoVTrajectory q) (hlen : 0 < Q.len)
    (hclosed : Q.term = Q.init) (R : Type*) [Ring R] :
    (Q.closedToVTrajectory hlen hclosed).weight R = Q.weight R := by
  simp only [VTrajectory.weight, CoVTrajectory.weight]; congr 1
  unfold VTrajectory.weightInt CoVTrajectory.weightInt
  rw [prod_neg_mul_int, prod_neg_mul_int]
  let P := Q.closedToVTrajectory hlen hclosed
  have hlenPQ : P.len = Q.len := rfl
  let revF : Fin P.len ≃ Fin Q.len :=
    ⟨fun k => ⟨if (k : ℕ) = 0 then 0 else Q.len - k, by
       have hk : (k : ℕ) < Q.len := k.isLt; split_ifs <;> omega⟩,
     fun j => ⟨if (j : ℕ) = 0 then 0 else P.len - j, by
       have hj : (j : ℕ) < P.len := j.isLt; split_ifs <;> omega⟩,
     fun k => Fin.ext (by
       have hk : (k : ℕ) < Q.len := k.isLt
       change (if (if (k : ℕ) = 0 then 0 else Q.len - (k : ℕ)) = 0 then 0
         else P.len - (if (k : ℕ) = 0 then 0 else Q.len - (k : ℕ))) = (k : ℕ)
       split_ifs <;> omega),
     fun j => Fin.ext (by
       have hj : (j : ℕ) < P.len := j.isLt
       change (if (if (j : ℕ) = 0 then 0 else P.len - (j : ℕ)) = 0 then 0
         else Q.len - (if (j : ℕ) = 0 then 0 else P.len - (j : ℕ))) = (j : ℕ)
       split_ifs <;> omega)⟩
  let revG : Fin P.len ≃ Fin Q.len :=
    ⟨fun k => ⟨Q.len - 1 - k, by have hk : (k : ℕ) < Q.len := k.isLt; omega⟩,
     fun k => ⟨Q.len - 1 - k, by have hk : (k : ℕ) < P.len := k.isLt; omega⟩,
     fun k => Fin.ext (by have hk : (k : ℕ) < Q.len := k.isLt; dsimp only; omega),
     fun k => Fin.ext (by have hk : (k : ℕ) < Q.len := k.isLt; dsimp only; omega)⟩
  let f : Fin P.len → ℤ := fun i => K.incidence ℤ (P.beta i.castSucc) (P.alpha i)
  let g : Fin P.len → ℤ := fun i => K.incidence ℤ (P.beta i.succ) (P.alpha i)
  let f' : Fin Q.len → ℤ := fun i => K.incidence ℤ (Q.tau i) (Q.beta i.castSucc)
  let g' : Fin Q.len → ℤ := fun i => K.incidence ℤ (Q.tau i) (Q.beta i.succ)
  have hf_eq : (∏ i : Fin P.len, f i) = ∏ j : Fin Q.len, f' j := by
    refine Fintype.prod_equiv revF f f' fun k => ?_
    have hk : (k : ℕ) < Q.len := k.isLt
    have hrevF : (revF k : ℕ) = if (k : ℕ) = 0 then 0 else Q.len - (k : ℕ) := rfl
    dsimp only [f, f']
    change K.incidence ℤ (if hi : (k.castSucc : ℕ) = 0 then Q.tau ⟨0, hlen⟩
        else Q.tau ⟨Q.len - (k.castSucc : ℕ),
          by rw [Fin.val_castSucc]; exact Nat.sub_lt hlen (Nat.pos_of_ne_zero (by
            rwa [Fin.val_castSucc] at hi))⟩)
      (Q.beta ⟨Q.len - (k : ℕ), by omega⟩) =
      K.incidence ℤ (Q.tau (revF k)) (Q.beta (revF k).castSucc)
    by_cases h0 : (k : ℕ) = 0
    · have hc : (k.castSucc : ℕ) = 0 := by simp [Fin.val_castSucc, h0]
      refine congrArg₂ (K.incidence ℤ) ((dite_eq_left hc).trans (congrArg Q.tau (Fin.ext ?_))) ?_
      · rw [hrevF, ite_eq_left h0]
      · have hb1 : Q.beta ⟨Q.len - (k : ℕ), by omega⟩ = Q.beta (Fin.last Q.len) :=
          congrArg Q.beta (Fin.ext (by simp [h0]))
        refine hb1.trans (Q.term_def.symm.trans (hclosed.trans (Q.init_def.trans
          (congrArg Q.beta (Fin.ext ?_)))))
        rw [Fin.val_castSucc, hrevF, ite_eq_left h0]; rfl
    · have hc : (k.castSucc : ℕ) ≠ 0 := by simp [Fin.val_castSucc, h0]
      refine congrArg₂ (K.incidence ℤ) ((dite_eq_right hc).trans (congrArg Q.tau (Fin.ext ?_)))
        (congrArg Q.beta (Fin.ext ?_))
      · rw [hrevF, ite_eq_right h0]; simp [Fin.val_castSucc]
      · rw [Fin.val_castSucc, hrevF, ite_eq_right h0]
  have hg_eq : (∏ i : Fin P.len, g i) = ∏ j : Fin Q.len, g' j := by
    refine Fintype.prod_equiv revG g g' fun k => ?_
    have hk : (k : ℕ) < Q.len := k.isLt
    have hrevG : (revG k : ℕ) = Q.len - 1 - (k : ℕ) := rfl
    dsimp only [g, g']
    change K.incidence ℤ (if hi : (k.succ : ℕ) = 0 then Q.tau ⟨0, hlen⟩
        else Q.tau ⟨Q.len - (k.succ : ℕ), by simp only [Fin.val_succ]; omega⟩)
      (Q.beta ⟨Q.len - (k : ℕ), by omega⟩) =
      K.incidence ℤ (Q.tau (revG k)) (Q.beta (revG k).succ)
    have hs : (k.succ : ℕ) ≠ 0 := by simp [Fin.val_succ]
    rw [dite_eq_right hs]
    refine congrArg₂ (K.incidence ℤ) (congrArg Q.tau (Fin.ext ?_)) (congrArg Q.beta (Fin.ext ?_))
    · simp only [Fin.val_succ]; rw [hrevG]; omega
    · simp only [Fin.val_succ]; rw [hrevG]; omega
  have hpow : (-1 : ℤ) ^ P.len = (-1 : ℤ) ^ Q.len := by rw [hlenPQ]
  change (-1 : ℤ) ^ P.len * (∏ i : Fin P.len, f i) * (∏ i : Fin P.len, g i) =
    (-1 : ℤ) ^ Q.len * (∏ i : Fin Q.len, f' i) * (∏ i : Fin Q.len, g' i)
  rw [hpow, hf_eq, hg_eq]

/-- The **critical chain** `criticalChain V R q σ` (often written `σ⃗^(V)`): the sum over all
`V`-trajectories `P` of dimension `q` starting at `σ` of `P.weight R • single P.termCell 1`. -/
def criticalChain (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) :
    TauCeti.OrderedSimplicialChain K R q :=
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  ∑ P : V.VTrajectory q with P.init = σ, P.weight R • Finsupp.single P.termCell 1

/-- The **co-critical chain** `coCriticalChain V R q σ` (often written `σ⃖^(V)`): the sum over
all co-`V`-trajectories `Q` of dimension `q` starting at `σ` of
`Q.weight R • single Q.termCell 1`. -/
def coCriticalChain (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) :
    TauCeti.OrderedSimplicialChain K R q :=
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  ∑ Q : V.CoVTrajectory q with Q.init = σ, Q.weight R • Finsupp.single Q.termCell 1

private theorem criticalChain_eq_sum (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) [Fintype (V.VTrajectory q)] :
    V.criticalChain hgrad hfin R q σ =
      ∑ P : V.VTrajectory q with P.init = σ, P.weight R • Finsupp.single P.termCell 1 := by
  unfold criticalChain
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem coCriticalChain_eq_sum (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) [Fintype (V.CoVTrajectory q)] :
    V.coCriticalChain hgrad hfin R q σ =
      ∑ Q : V.CoVTrajectory q with Q.init = σ, Q.weight R • Finsupp.single Q.termCell 1 := by
  unfold coCriticalChain
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `σ` is not a `q`-face of `K`, its critical chain is zero. -/
theorem criticalChain_eq_zero_of_not_mem (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι} (h : ¬ (σ ∈ K ∧ σ.card = q + 1)) :
    V.criticalChain hgrad hfin R q σ = 0 := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  rw [criticalChain_eq_sum]; apply Finset.sum_eq_zero
  intro P hP; rw [Finset.mem_filter] at hP; exact (h (hP.2 ▸ P.beta_mem 0)).elim

/-- If `σ` is not a `q`-face of `K`, its co-critical chain is zero. -/
theorem coCriticalChain_eq_zero_of_not_mem (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι} (h : ¬ (σ ∈ K ∧ σ.card = q + 1)) :
    V.coCriticalChain hgrad hfin R q σ = 0 := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  rw [coCriticalChain_eq_sum]; apply Finset.sum_eq_zero
  intro Q hQ; rw [Finset.mem_filter] at hQ; exact (h (hQ.2 ▸ Q.beta_mem 0)).elim

/-- The coefficient of a critical `q`-cell `σ` in its own critical chain is `1`. -/
theorem criticalChain_apply_self (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    (hcrit : V.IsCritical σ) (hcard : σ.card = q + 1) :
    V.criticalChain hgrad hfin R q σ ⟨⟨σ, hcrit.1⟩, hcard⟩ = 1 := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  rw [criticalChain_eq_sum, Finsupp.finsetSum_apply]
  let P₀ : V.VTrajectory q := VTrajectory.refl V hcrit.1 hcard
  have hsum : ∀ x ∈ (Finset.univ.filter (fun P : V.VTrajectory q => P.init = σ)),
      x ≠ P₀ → (x.weight R • Finsupp.single x.termCell (1 : R)) ⟨⟨σ, hcrit.1⟩, hcard⟩ = 0 := by
    intro P hP hne; rw [Finset.mem_filter] at hP
    by_cases hterm : P.term = σ
    · have hlen0 : P.len = 0 := by
        by_contra hnz; exact hgrad P (Nat.pos_of_ne_zero hnz) (hterm.trans hP.2.symm)
      exfalso; apply hne; apply VTrajectory.ext hlen0
      intro i; rw [show i = 0 from Fin.ext (by omega)]; exact hP.2
    · have hcne : P.termCell ≠ ⟨⟨σ, hcrit.1⟩, hcard⟩ :=
        fun heq => hterm (congrArg (fun c => c.1.1) heq)
      simp [hcne]
  have hmem0 : P₀ ∈ Finset.univ.filter (fun P : V.VTrajectory q => P.init = σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, rfl⟩
  rw [Finset.sum_eq_single P₀ hsum (fun hmem => False.elim (hmem hmem0))]
  have htc : P₀.termCell = ⟨⟨σ, hcrit.1⟩, hcard⟩ := Subtype.ext (Subtype.ext rfl)
  simp [htc, VTrajectory.weight_refl (P := P₀) rfl R]

/-- The coefficient of a critical `q`-cell `σ` in its own co-critical chain is `1`. -/
theorem coCriticalChain_apply_self (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    (hcrit : V.IsCritical σ) (hcard : σ.card = q + 1) :
    V.coCriticalChain hgrad hfin R q σ ⟨⟨σ, hcrit.1⟩, hcard⟩ = 1 := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  rw [coCriticalChain_eq_sum, Finsupp.finsetSum_apply]
  let Q₀ : V.CoVTrajectory q := CoVTrajectory.refl V hcrit.1 hcard
  have hsum : ∀ x ∈ (Finset.univ.filter (fun Q : V.CoVTrajectory q => Q.init = σ)),
      x ≠ Q₀ → (x.weight R • Finsupp.single x.termCell (1 : R)) ⟨⟨σ, hcrit.1⟩, hcard⟩ = 0 := by
    intro Q hQ hne; rw [Finset.mem_filter] at hQ
    by_cases hterm : Q.term = σ
    · have hlen0 : Q.len = 0 := by
        by_contra hnz
        exact hgrad.no_closed_coVTrajectory Q (Nat.pos_of_ne_zero hnz) (hterm.trans hQ.2.symm)
      exfalso; apply hne; apply CoVTrajectory.ext hlen0
      intro i; rw [show i = 0 from Fin.ext (by omega)]; exact hQ.2
    · have hcne : Q.termCell ≠ ⟨⟨σ, hcrit.1⟩, hcard⟩ :=
        fun heq => hterm (congrArg (fun c => c.1.1) heq)
      simp [hcne]
  have hmem0 : Q₀ ∈ Finset.univ.filter (fun Q : V.CoVTrajectory q => Q.init = σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ Q₀, rfl⟩
  rw [Finset.sum_eq_single Q₀ hsum (fun hmem => False.elim (hmem hmem0))]
  have htc : Q₀.termCell = ⟨⟨σ, hcrit.1⟩, hcard⟩ := Subtype.ext (Subtype.ext rfl)
  simp [htc, CoVTrajectory.weight_refl (Q := Q₀) rfl R]

/-- The support of `criticalChain V R q σ` is contained in `{σ} ∪ V.downSet`. -/
theorem criticalChain_support_subset (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    {c : K.RealizationCell q} (hc : c ∈ (V.criticalChain hgrad hfin R q σ).support) :
    c.1.1 = σ ∨ c.1.1 ∈ V.downSet := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  rw [Finsupp.mem_support_iff, criticalChain_eq_sum, Finsupp.finsetSum_apply] at hc
  obtain ⟨P, hP, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_filter] at hP
  have hceq : P.termCell = c := by
    by_contra hne; apply hterm_ne; simp [hne]
  rw [← hceq]
  by_cases hlen : P.len = 0
  · exact Or.inl ((VTrajectory.init_eq_term_of_len_zero hlen).symm.trans hP.2)
  · exact Or.inr (VTrajectory.term_mem_downSet_of_pos (Nat.pos_of_ne_zero hlen))

/-- The support of `coCriticalChain V R q σ` is contained in `{σ} ∪ V.upSet`. -/
theorem coCriticalChain_support_subset (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    {c : K.RealizationCell q} (hc : c ∈ (V.coCriticalChain hgrad hfin R q σ).support) :
    c.1.1 = σ ∨ c.1.1 ∈ V.upSet := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  rw [Finsupp.mem_support_iff, coCriticalChain_eq_sum, Finsupp.finsetSum_apply] at hc
  obtain ⟨Q, hQ, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_filter] at hQ
  have hceq : Q.termCell = c := by
    by_contra hne; apply hterm_ne; simp [hne]
  rw [← hceq]
  by_cases hlen : Q.len = 0
  · exact Or.inl ((CoVTrajectory.init_eq_term_of_len_zero hlen).symm.trans hQ.2)
  · exact Or.inr (CoVTrajectory.term_mem_upSet_of_pos (Nat.pos_of_ne_zero hlen))

end WeightsAndCriticalChains

end PreAbstractSimplicialComplex.FormanVectorField
